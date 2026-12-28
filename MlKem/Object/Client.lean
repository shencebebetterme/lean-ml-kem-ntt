import MlKem.Object.Frame
import MlKem.Object.Key

/-!
Compose three local memory views. Each call gets a fresh caller image.
Each row gets a fresh iterator image. The encoder sees all completed rows.
The glue is a Lean model of the client, with no global allocator or alias model.
-/
namespace MlKem.Object.Client
open PublicKey Machine
variable {k : Nat}

structure Context where
  caller : Frame.Caller
  scratch : Frame.Scratch
  bases : Window.Bases
  first : Nat
  surroundings : Window.Surroundings
  padding : Encoder.Region

structure Valid (c : Context) (k : Nat) : Prop where
  call : Frame.Valid false c.caller.site
  slice : Window.Valid c.bases c.first k

def forwards (c : Context) (v : Vector Poly k) : Option (Vector Lanes k) :=
  v.mapM fun a => Frame.invoke false c.caller c.scratch (load a)

def rows (c : Context) (x : Inputs k) : Option (Vector Lanes k) := do
  let sh ← forwards c x.s
  let eh ← forwards c x.e
  Vector.ofFnM fun i : Fin k =>
    rowAt c.bases c.first c.surroundings x.matrix[i.val] sh eh[i.val]

def publicBytes (c : Context) (x : Inputs k) : Option (List Octet) := do
  let v ← rows c x
  Encoder.serialize k (Encoder.image (fun i : Fin k => v[i.val]) x.rho c.padding)

theorem forwards_eq (c : Context) (v : Vector Poly k) (h : Valid c k) :
    forwards c v = some (PublicKey.transform v) := by
  have e : (fun a => Frame.invoke false c.caller c.scratch (load a)) =
      fun a => (pure ((Object.forward ∘ load) a) : Option _) :=
    funext fun a => Frame.invoke_eq _ _ _ h.call
  rw [forwards, e, Vector.mapM_pure]
  rfl

theorem rows_eq (c : Context) (x : Inputs k) (h : Valid c k) :
    rows c x = some (Encoder.outputRows x) := by
  have each : (fun i : Fin k => rowAt c.bases c.first c.surroundings x.matrix[i.val]
      (PublicKey.transform x.s) (PublicKey.transform x.e)[i.val]) =
      fun i : Fin k => (pure (row x.matrix[i.val] (PublicKey.transform x.s) (PublicKey.transform x.e)[i.val]) : Option _) := by
    funext i
    rw [rowAt, Window.accumulate_eq _ _ _ _
      (by simpa only [operands, List.length_map, List.length_finRange] using h.slice)]
    rfl
  simp only [rows, forwards_eq c _ h, Bind.bind, Option.bind_some, each, Vector.ofFnM_pure]
  rfl

/-- All calls, iterator loops and packing loops return successfully.
The only layout hypotheses are local to the transform and paired iterator. -/
theorem publicBytes_correct (c : Context) (x : Inputs k) (v : Valid c k)
    (hk : 2 ≤ k) (h : k ≤ 4) :
    (publicBytes c x).map (List.map BitVec.toNat) = some (spec x) := by
  rw [publicBytes, rows_eq c x v]
  exact Encoder.publicBytes_correct x c.padding hk h

/-- The executable ACVP comparison uses nonzero memory, unaligned
input and output buffers and an iterator that skips a prefix. -/
def fixture : Context :=
  ⟨⟨⟨32760,1025,2049⟩, fun _ => 43, ⟨fun _ => 11, fun _ => 12, fun _ => 13⟩⟩,
    ⟨fun _ _ => 321, fun _ _ => 456, fun _ => 173⟩,
    ⟨4096,16384⟩, 3, ⟨fun _ => 83, fun _ => 123, fun _ _ => 49⟩, fun _ => 165⟩

theorem fixture_valid (hk : k ≤ 4) : Valid fixture k :=
  ⟨Frame.fixture false, Window.example_layout hk⟩

end MlKem.Object.Client
