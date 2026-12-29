import Init

/-!
A local file adapter for opaque public bytes. A two-byte big-endian length is
followed by the payload. Each write offers a prefix of the remaining frame.
Reads use a full regular-file read or stop at EOF. The vector lengths may
change between calls and between directions. Empty vectors are allowed.

The certificate records the supplied write vectors and the *post*-read
vectors. Unused read capacity starts filled with the byte 0xa5. The model
compares these values, with no assumption about the source of the payload.
-/

namespace MlKem.Vectored

abbrev Bytes := List Nat

def frame (payload : Bytes) : Bytes :=
  payload.length / 256 :: payload.length % 256 :: payload

/-- Parse one frame and leave the following stream untouched. -/
def unpack : Bytes → Option (Bytes × Bytes)
  | hi :: lo :: rest =>
    let n := 256 * hi + lo
    if hi < 256 ∧ lo < 256 ∧ n ≤ rest.length then some (rest.take n, rest.drop n)
    else none
  | _ => none

theorem unpack_frame (payload trailer : Bytes) (fits : payload.length < 65536) :
    unpack (frame payload ++ trailer) = some (payload, trailer) := by
  have high : payload.length / 256 < 256 := by omega
  have low : payload.length % 256 < 256 := by omega
  simp [frame, unpack, Nat.div_add_mod, high, low]

inductive Direction where
  | write
  | read
  deriving DecidableEq

structure Call where
  offset : Nat
  count : Nat
  buffers : List Bytes
  deriving Inhabited

def Call.image (c : Call) : Bytes := c.buffers.flatten

def Call.used (c : Call) : Bytes := c.image.take c.count

def moved (calls : List Call) : Nat := (calls.map Call.count).sum

def gather (calls : List Call) : Bytes := calls.flatMap Call.used

def marker : Nat := 165

/-- Count changed or missing bytes at fixed positions, including any length difference. -/
def differences (a b : Bytes) : Nat :=
  (a.zip b).countP (fun (x, y) => x != y) + (a.length - b.length) + (b.length - a.length)

/-- Local consistency at one cursor. A positive write may consume only part
of the offered vectors. A zero-byte read is possible only at EOF. -/
def Call.allowed (c : Call) (d : Direction) (cursor : Nat) (rest : Bytes) : Bool :=
  c.offset == cursor &&
  match d with
  | .write =>
    decide (0 < c.count ∧ c.count ≤ c.image.length) &&
    c.image == rest.take c.image.length
  | .read =>
    decide (0 < c.image.length) && c.count == min c.image.length rest.length &&
    c.image == rest.take c.count ++ List.replicate (c.image.length - c.count) marker

def run (d : Direction) (cursor : Nat) (rest : Bytes) : List Call → Bool
  | [] => rest.isEmpty
  | c :: cs => c.allowed d cursor rest && run d (cursor + c.count) (rest.drop c.count) cs

structure Trace where
  payload : Bytes
  file : Bytes
  writes : List Call
  reads : List Call

/-- The independently observed file must contain the bytes consumed by
the writes. The read checker sees only that file and the read calls. -/
def check (t : Trace) : Bool :=
  decide (t.payload.length < 65536) &&
  t.payload.all (fun b => decide (b < 256)) &&
  run .write 0 (frame t.payload) t.writes &&
  t.file == gather t.writes &&
  run .read 0 t.file t.reads

/-- An individual call in the context of the *original* stream, after
the preceding calls have transferred `cursor` bytes. -/
structure Window (d : Direction) (cursor : Nat) (rest : Bytes) (c : Call) : Prop where
  start : c.offset = cursor
  fits : c.count ≤ c.image.length
  available : c.count ≤ rest.length
  content : c.used = rest.take c.count
  wrote : d = .write → 0 < c.count
  offered : d = .write → c.image = rest.take c.image.length
  space : d = .read → 0 < c.image.length
  returned : d = .read → c.count = min c.image.length rest.length
  untouched : d = .read → c.image.drop c.count = List.replicate (c.image.length - c.count) marker

/-- Each prefix is a contiguous prefix of `wire`, including the case of
a short call that ends inside an individual vector. -/
structure Delivery (d : Direction) (wire : Bytes) (calls : List Call) : Prop where
  total : moved calls = wire.length
  assembled : gather calls = wire
  prefixes : ∀ pre post, calls = pre ++ post →
    moved pre ≤ wire.length ∧ gather pre = wire.take (moved pre)
  steps : ∀ pre c post, calls = pre ++ c :: post →
    Window d (moved pre) (wire.drop (moved pre)) c

/-- Both directions refer to the same source. Parsing works with *any*
subsequent bytes, and every payload position survives reassembly. -/
structure Lossless (t : Trace) : Prop where
  fits : t.payload.length < 65536
  octets : ∀ b ∈ frame t.payload, b < 256
  storage : t.file = frame t.payload
  written : Delivery .write (frame t.payload) t.writes
  received : Delivery .read (frame t.payload) t.reads
  decoded : ∀ trailer, unpack (gather t.reads ++ trailer) = some (t.payload, trailer)
  payloadAt : ∀ i : Nat, (gather t.reads)[i + 2]? = t.payload[i]?

variable {d : Direction} {cursor : Nat} {rest wire : Bytes} {c : Call} {calls : List Call}

theorem window_of_allowed (h : c.allowed d cursor rest = true) : Window d cursor rest c := by
  cases d <;> simp only [Call.allowed, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  · obtain ⟨start, ⟨positive, fits⟩, offered⟩ := h
    have size := congrArg List.length offered
    rw [List.length_take] at size
    refine ⟨start, fits, by omega, ?_, fun _ => positive, fun _ => offered,
      nofun, nofun, nofun⟩
    rw [Call.used, offered, List.take_take, Nat.min_eq_left fits]
  · obtain ⟨start, ⟨space, returned⟩, image⟩ := h
    have len := List.length_take_of_le (show c.count ≤ rest.length by omega)
    refine ⟨start, by omega, by omega, ?_, nofun, nofun, fun _ => space,
      fun _ => returned, ?_⟩
    · rw [Call.used, image, List.take_left' len]
    · intro _
      exact (congrArg (List.drop c.count) image).trans (List.drop_left' len)

theorem Window.allowed (h : Window d cursor rest c) : c.allowed d cursor rest = true := by
  cases d <;> simp only [Call.allowed, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  · exact ⟨h.start, ⟨h.wrote rfl, h.fits⟩, h.offered rfl⟩
  · refine ⟨h.start, ⟨h.space rfl, h.returned rfl⟩, ?_⟩
    calc
      c.image = c.used ++ c.image.drop c.count := (List.take_append_drop _ _).symm
      _ = _ := by rw [h.content, h.untouched rfl]

private theorem moved_cons (cs : List Call) : moved (c :: cs) = c.count + moved cs := by
  simp [moved]

private theorem gather_cons (cs : List Call) : gather (c :: cs) = c.used ++ gather cs := by
  simp [gather]

/-- Splitting a replay after any number of calls yields the next cursor
and exact unconsumed suffix, independent of vector boundaries. -/
theorem run_split (pre post : List Call) (h : run d cursor rest (pre ++ post) = true) :
    moved pre ≤ rest.length ∧ gather pre = rest.take (moved pre) ∧
    run d (cursor + moved pre) (rest.drop (moved pre)) post = true := by
  induction pre generalizing cursor rest with
  | nil => simpa [moved, gather] using h
  | cons c cs ih =>
    simp only [List.cons_append, run, Bool.and_eq_true] at h
    have event := window_of_allowed h.1
    obtain ⟨bound, bytes, next⟩ := ih h.2
    rw [List.length_drop] at bound
    rw [moved_cons, gather_cons, event.content, bytes, List.take_add, ← Nat.add_assoc,
        ← List.drop_drop]
    exact ⟨by have := event.available; omega, rfl, next⟩

theorem delivery_of_run (h : run d 0 wire calls = true) : Delivery d wire calls := by
  obtain ⟨bound, assembled, final⟩ := run_split calls [] (by simpa using h)
  rw [run, List.isEmpty_iff] at final
  have size := congrArg List.length final
  rw [List.length_drop, List.length_nil] at size
  have total : moved calls = wire.length := by omega
  refine ⟨total, by rw [assembled, total, List.take_length], ?_, ?_⟩
  · intro pre post split
    obtain ⟨limit, data, _⟩ := run_split pre post (split ▸ h : run d 0 wire (pre ++ post) = true)
    exact ⟨limit, data⟩
  · intro pre c post split
    rw [split] at h
    have next := (run_split pre (c :: post) h).2.2
    rw [Nat.zero_add, run, Bool.and_eq_true] at next
    exact window_of_allowed next.1

/-- A semantic delivery is sufficient for the executable checker as well.
In particular a rejected trace cannot satisfy the same specification. -/
theorem Delivery.run_eq (delivery : Delivery d wire calls) : run d 0 wire calls = true := by
  suffices ∀ pre post, calls = pre ++ post →
      run d (moved pre) (wire.drop (moved pre)) post = true from
    by simpa [moved] using this [] calls rfl
  intro pre post
  induction post generalizing pre with
  | nil =>
    intro split
    have total := delivery.total
    rw [split, List.append_nil] at total
    simp [total, run]
  | cons c cs ih =>
    intro split
    rw [run, Bool.and_eq_true, List.drop_drop]
    refine ⟨(delivery.steps pre c cs split).allowed, ?_⟩
    have next := ih (pre ++ [c]) (by simpa using split)
    have eq : moved (pre ++ [c]) = moved pre + c.count := by simp [moved]
    rw [eq] at next
    exact next

theorem sound {t : Trace} (checked : check t = true) : Lossless t := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at checked
  obtain ⟨⟨⟨⟨fits, octets⟩, written⟩, file⟩, read⟩ := checked
  have w := delivery_of_run written
  have storage := file.trans w.assembled
  rw [storage] at read
  have r := delivery_of_run read
  refine ⟨fits, ?_, storage, w, r, ?_, ?_⟩
  · intro b hb
    simp only [frame, List.mem_cons] at hb
    rcases hb with rfl | rfl | hb
    · omega
    · omega
    · exact octets b hb
  · intro trailer
    rw [r.assembled]
    exact unpack_frame t.payload trailer fits
  · intro i
    rw [r.assembled, frame, List.getElem?_cons_succ, List.getElem?_cons_succ]

theorem complete {t : Trace} (h : Lossless t) : check t = true := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true]
  refine ⟨⟨⟨⟨h.fits, ?_⟩, h.written.run_eq⟩, h.storage.trans h.written.assembled.symm⟩, ?_⟩
  · intro b hb
    exact h.octets b (by simp [frame, hb])
  · rw [h.storage]
    exact h.received.run_eq

/-- At arbitrary output vector boundaries, each returned slot belongs to
the indicated absolute stream position. Read capacity past the return
count retains its initial marker, including whole untouched vectors. -/
theorem Delivery.cell (delivery : Delivery d wire calls) (pre post : List Call)
    (split : calls = pre ++ c :: post) (front back : List Bytes) (slot : Bytes)
    (layout : c.buffers = front ++ slot :: back) (j : Nat) (bound : j < slot.length) :
    let k := front.flatten.length + j
    slot[j]? = if d = .read ∧ c.count ≤ k then some marker else wire[moved pre + k]? := by
  let k := front.flatten.length + j
  have w := delivery.steps pre c post split
  have inside : k < c.image.length := by
    simp only [k, Call.image, layout, List.flatten_append, List.flatten_cons, List.length_append]
    omega
  have pos : c.image[k]? = slot[j]? := by
    rw [Call.image, layout, List.flatten_append, List.flatten_cons,
      List.getElem?_append_right (by unfold k; omega)]
    simp only [k, Nat.add_sub_cancel_left, List.getElem?_append_left bound]
  change slot[j]? = if d = .read ∧ c.count ≤ k then some marker else wire[moved pre + k]?
  rw [← pos]
  cases d with
  | write =>
    rw [ite_eq_right (by simp)]
    have eq := congrArg (fun xs => xs[k]?) (w.offered rfl)
    simpa only [List.getElem?_take, ite_eq_left inside, List.getElem?_drop] using eq
  | read =>
    by_cases h : c.count ≤ k
    · rw [ite_eq_left ⟨rfl, h⟩]
      have eq := congrArg (fun xs => xs[k - c.count]?) (w.untouched rfl)
      rw [List.getElem?_drop, Nat.add_sub_of_le h, List.getElem?_replicate_of_lt (by omega)] at eq
      exact eq
    · rw [ite_eq_right (fun hf => h hf.2)]
      have eq := congrArg (fun xs => xs[k]?) w.content
      simpa only [Call.used, List.getElem?_take, ite_eq_left (Nat.lt_of_not_ge h),
        List.getElem?_drop] using eq

/-- Cut even inside a short call. An in-progress reader can expose this
prefix before it has seen a complete frame. -/
theorem Delivery.cut (delivery : Delivery d wire calls) (pre post : List Call)
    (split : calls = pre ++ c :: post) (n : Nat) (partialCount : n ≤ c.count) :
    gather pre ++ c.image.take n = wire.take (moved pre + n) := by
  have window := delivery.steps pre c post split
  have slice := congrArg (List.take n) window.content
  simp only [Call.used, List.take_take, Nat.min_eq_left partialCount] at slice
  rw [(delivery.prefixes pre (c :: post) split).2, slice, List.take_add]

/-- The positional ranges actually transferred cover each file position
once, in order. This holds even when all payload bytes are identical. -/
theorem Delivery.positions (delivery : Delivery d wire calls) :
    calls.flatMap (fun c => List.range' c.offset c.count) = List.range wire.length := by
  suffices ∀ (cs : List Call) (pos : Nat) (xs : Bytes), run d pos xs cs = true →
      cs.flatMap (fun c => List.range' c.offset c.count) = List.range' pos xs.length from
    (this calls 0 wire delivery.run_eq).trans List.range_eq_range'.symm
  intro cs
  induction cs with
  | nil =>
    intro pos xs ok
    rw [run, List.isEmpty_iff] at ok
    simp [ok]
  | cons c cs ih =>
    intro pos xs ok
    rw [run, Bool.and_eq_true] at ok
    have h := window_of_allowed ok.1
    simp only [List.flatMap_cons, ih _ _ ok.2, h.start, List.length_drop,
      List.range'_append_1, Nat.add_sub_of_le h.available]

end MlKem.Vectored
