import MlKem.AVX2.Transform

/-!
Physical register snapshots after each butterfly, before the next shuffle.
Separate routing from arithmetic so the same tracer can run the quoted
Rust bodies. The last snapshot is tied definitionally to the proved model.
-/
namespace MlKem.AVX2
open Machine

def captureForward (op : Op I16) (x : Lanes) : Vector Lanes 7 :=
  let a := applyRoute (long 8) (op .l128) x
  let b := applyRoute (long 4) (op .l64) a
  let c := applyRoute (long 2) (op .l32) b
  let d := applyRoute (long 1) (op .l16) c
  let e := applyRoute (short 8) (op .l8) (permute packed8 d)
  let f := applyRoute (short 4) (op .l4) (permute quarters e)
  let g := applyRoute (short 2) (op .l2) (permute split f)
  #v[a, b, c, d, e, f, g]

def captureInverse (op : Op I16) (reduce : I16 → I16) (x : Lanes) : Vector Lanes 7 :=
  let x := permute split (permute quarters (permute packed8 x))
  let a := applyRoute (short 2) (op .l2) x
  let b := applyRoute (short 4) (op .l4) (permute join a)
  let c := applyRoute (short 8) (op .l8) (permute quarters b)
  let reduced := (permute halves c).map reduce
  let d := applyRoute (long 1) (op .l16) reduced
  let e := applyRoute (long 2) (op .l32) d
  let f := applyRoute (long 4) (op .l64) e
  let g := applyRoute (long 8) (op .l128) f
  #v[a, b, c, d, e, f, g]

def forwardTrace := captureForward forwardOp
def inverseTrace := captureInverse lazyOp barrett

def finishForward (v : Lanes) :=
  (permute halves (permute quarters (permute join v))).map fun a => canonicalize (barrett a)

def finishInverse (v : Lanes) :=
  v.map fun a => canonicalize (mulConst a invScale)

theorem forwardTrace_correct (x : Lanes) :
    finishForward (forwardTrace x)[6] = forward x := rfl

theorem inverseTrace_correct (x : Lanes) :
    finishInverse (inverseTrace x)[6] = inverse x := rfl

end MlKem.AVX2
