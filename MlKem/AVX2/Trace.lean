import MlKem.AVX2.Transform

/-!
Physical register snapshots after each butterfly, before the next shuffle.
The last snapshot is tied definitionally to the proved model.
-/
namespace MlKem.AVX2
open Machine

def forwardTrace (x : Lanes) : Vector Lanes 7 :=
  let a := applyRoute (long 8) (forwardOp .l128) x
  let b := applyRoute (long 4) (forwardOp .l64) a
  let c := applyRoute (long 2) (forwardOp .l32) b
  let d := applyRoute (long 1) (forwardOp .l16) c
  let e := applyRoute (short 8) (forwardOp .l8) (permute packed8 d)
  let f := applyRoute (short 4) (forwardOp .l4) (permute quarters e)
  let g := applyRoute (short 2) (forwardOp .l2) (permute split f)
  #v[a, b, c, d, e, f, g]

def inverseTrace (x : Lanes) : Vector Lanes 7 :=
  let x := permute split (permute quarters (permute packed8 x))
  let a := applyRoute (short 2) (lazyOp .l2) x
  let b := applyRoute (short 4) (lazyOp .l4) (permute join a)
  let c := applyRoute (short 8) (lazyOp .l8) (permute quarters b)
  let reduced := (permute halves c).map barrett
  let d := applyRoute (long 1) (lazyOp .l16) reduced
  let e := applyRoute (long 2) (lazyOp .l32) d
  let f := applyRoute (long 4) (lazyOp .l64) e
  let g := applyRoute (long 8) (lazyOp .l128) f
  #v[a, b, c, d, e, f, g]

def finishForward (v : Lanes) :=
  (permute halves (permute quarters (permute join v))).map fun a => canonicalize (barrett a)

def finishInverse (v : Lanes) :=
  v.map fun a => canonicalize (mulConst a invScale)

theorem forwardTrace_correct (x : Lanes) :
    finishForward (forwardTrace x)[6] = forward x := rfl

theorem inverseTrace_correct (x : Lanes) :
    finishInverse (inverseTrace x)[6] = inverse x := rfl

end MlKem.AVX2
