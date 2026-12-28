import MlKem.Object.Decode

/-!
Outer instructions for the pinned AVX2 transform symbols. The RIP
displacement on an indirect call is zero in the archive. The target
annotation is checked separately against the relocation in each build.
-/
namespace MlKem.Object.Frame

inductive Target where
  | plain | memcpy | sign
  deriving DecidableEq, Repr

structure Instruction where
  code : List Nat
  target : Target := .plain
  deriving DecidableEq, Repr

abbrev Code := List Instruction

def direct (bs : List Nat) : Instruction := {code := bs}

def call (t : Target) : Instruction := ⟨[0xff,0x15,0,0,0,0], t⟩

def le (n : Nat) := [n%256, n/256%256, n/65536%256, n/16777216%256]

structure Plan where
  size : Nat
  into : Nat
  first : Nat
  temp : Nat
  fromCore : Nat
  second : Nat
  deriving DecidableEq, Repr

def prelude (p : Plan) : Code :=
  [direct [0x55], direct [0x48,0x89,0xe5], direct [0x41,0x56], direct [0x53],
   direct [0x48,0x83,0xe4,0xe0], direct ([0x48,0x81,0xec] ++ le p.size),
   direct [0x48,0x89,0xfb],
   direct (if p.into == 0 then [0x48,0x89,0xe7] else [0x48,0x8d,0x7c,0x24,p.into]),
   direct ([0xba] ++ le p.first), call .memcpy]

def epilogue (p : Plan) : Code :=
  [direct ([0x4c,0x8d,0xb4,0x24] ++ le p.temp),
   direct (if p.fromCore == 0 then [0x48,0x89,0xe6] else [0x48,0x8d,0x74,0x24,p.fromCore]),
   direct ([0xba] ++ le p.second), direct [0x4c,0x89,0xf7], direct [0xc5,0xf8,0x77],
   call .memcpy, direct [0x48,0x89,0xdf], direct [0x4c,0x89,0xf6], call .sign,
   direct [0x48,0x8d,0x65,0xf0], direct [0x5b], direct [0x41,0x5e], direct [0x5d],
   direct [0xc3]]

def signStart (n : Nat) := [direct ([0x48,0x81,0xec] ++ le n), direct [0x48,0x89,0xf8]]
def signEnd (n : Nat) := [direct ([0x48,0x81,0xc4] ++ le n), direct [0xc3]]
def signEntry := signStart 680
def signExit := signEnd 680

def expected (inv : Bool) : Plan :=
  if inv then ⟨0x520,0x60,512,0x320,0x60,512⟩ else ⟨0x4e0,0,512,0x2e0,0,512⟩

def entry (inv : Bool) := prelude (expected inv)
def finish (inv : Bool) := epilogue (expected inv)

private def row (code : Code) (i : Nat) : List Nat :=
  ((code[i]?).map Instruction.code).getD []

private def immediate (bytes : List Nat) : Nat :=
  match bytes with
  | [a,b,c,d] => a + 256*b + 65536*c + 16777216*d
  | _ => 0

private def offset (bytes : List Nat) := bytes[4]?.getD 0

/-- Exact opcode and register patterns. The immediate fields are interpreted,
so a well-formed program with the wrong count has different behavior. -/
def decode (start stop : Code) : Option Plan := do
  let p : Plan := ⟨immediate ((row start 5).drop 3), offset (row start 7),
    immediate ((row start 8).drop 1), immediate ((row stop 0).drop 4),
    offset (row stop 1), immediate ((row stop 2).drop 1)⟩
  guard (p.size < 2^31 && p.temp < 2^31 && p.into < 128 && p.fromCore < 128)
  guard ((start ++ stop).all fun r => r.code.all (· < 256))
  guard (start == prelude p && stop == epilogue p)
  return p

def signSize (start stop : Code) : Option Nat := do
  let n := immediate ((row start 0).drop 3)
  guard (n < 2^31 && start == signStart n && stop == signEnd n)
  return n

theorem size_eq : signSize signEntry signExit = some 680 := by decide +kernel

theorem decoded (inv : Bool) : decode (entry inv) (finish inv) = some (expected inv) := by
  cases inv <;> decide +kernel

def workOffset (inv : Bool) := 32*(base inv - 16)

theorem fields (inv : Bool) :
    expected inv = ⟨frame inv, workOffset inv, 512, frame inv - 512, workOffset inv, 512⟩ := by
  cases inv <;> rfl

end MlKem.Object.Frame
