import Lean
import MlKem.Machine.Lane

/-!
A small, closed quotation for the lane expressions in the pinned Rust sources.
The grammar is intentionally narrow. It interprets arithmetic on fixed-width
words in release mode. Only two disjoint, already-borrowed scalar locations
are used by the input snippets. A write shadows the old value.
-/
namespace MlKem.Source
open Lean Machine

declare_syntax_cat laneExpr
declare_syntax_cat laneBody

scoped syntax:max num : laneExpr
scoped syntax:max ident : laneExpr
scoped syntax:max "*" ident : laneExpr
scoped syntax:max "(" laneExpr ")" : laneExpr
scoped syntax:max "(" laneExpr "," laneExpr ","? ")" : laneExpr
scoped syntax:max ident "(" laneExpr,+,? ")" : laneExpr
scoped syntax:max ident "::" "<" num ">" "(" laneExpr,+ ")" : laneExpr
scoped syntax:max ident "." ident "(" laneExpr ")" : laneExpr
scoped syntax:max "i32" "::" "from" "(" laneExpr ")" : laneExpr
scoped syntax:max "<" "i16" "as" "Lane" ">" "::" ident "(" laneExpr "," laneExpr ")" : laneExpr
scoped syntax:max "F" "::" "Lane" "::" ident "(" laneExpr,+ ")" : laneExpr
scoped syntax:max "F" "::" ident "(" laneExpr ")" : laneExpr
scoped syntax:90 laneExpr:91 "as" "i16" : laneExpr
scoped syntax:90 laneExpr:91 "as" "i32" : laneExpr
scoped syntax:80 laneExpr:80 "*" laneExpr:81 : laneExpr
scoped syntax:80 laneExpr:80 "/" laneExpr:81 : laneExpr
scoped syntax:70 laneExpr:70 "+" laneExpr:71 : laneExpr
scoped syntax:70 laneExpr:70 "-" laneExpr:71 : laneExpr
scoped syntax:65 laneExpr:65 ">>" laneExpr:66 : laneExpr
scoped syntax:65 laneExpr:65 "<<" laneExpr:66 : laneExpr
scoped syntax:60 laneExpr:60 "&" laneExpr:61 : laneExpr

scoped syntax laneExpr : laneBody
scoped syntax "const" ident ":" "i16" "=" laneExpr ";" laneBody : laneBody
scoped syntax "let" ident "=" laneExpr ";" laneBody : laneBody
scoped syntax "let" ident "=" "|" ident ":" "i16" "," ident ":" "i16" "|"
  laneExpr ";" laneBody : laneBody
scoped syntax "*" ident "=" laneExpr ";" laneBody : laneBody

scoped syntax "lane%{" laneExpr "}" : term
scoped syntax "rust%{" laneBody "}" : term

macro_rules
  | `(rust%{ $x:laneExpr }) => `(lane%{ $x })
  | `(rust%{ const $x:ident : i16 = $v:laneExpr; $rest:laneBody }) =>
    `(let $x : I16 := lane%{ $v }; rust%{ $rest })
  | `(rust%{ let $x:ident = $v:laneExpr; $rest:laneBody }) =>
    `(let $x := lane%{ $v }; rust%{ $rest })
  | `(rust%{ let $f:ident = |$x:ident : i16, $y:ident : i16| $v:laneExpr; $rest:laneBody }) =>
    `(let $f := fun ($x $y : I16) => lane%{ $v }; rust%{ $rest })
  | `(rust%{ *$x:ident = $v:laneExpr; $rest:laneBody }) =>
    `(let $x := lane%{ $v }; rust%{ $rest })

macro_rules
  | `(lane%{ $x:num }) => pure x
  | `(lane%{ $x:ident }) => pure x
  | `(lane%{ *$x:ident }) => pure x
  | `(lane%{ ($x:laneExpr) }) => `(lane%{ $x })
  | `(lane%{ ($x:laneExpr, $y:laneExpr $[,]?) }) => `((lane%{ $x }, lane%{ $y }))
  | `(lane%{ $x:laneExpr as i16 }) => `(BitVec.setWidth 16 (lane%{ $x }))
  | `(lane%{ $x:laneExpr as i32 }) => `(BitVec.signExtend 32 (lane%{ $x }))
  | `(lane%{ i32::from($x:laneExpr) }) => `(BitVec.signExtend 32 (lane%{ $x }))
  | `(lane%{ $x:laneExpr * $y:laneExpr }) => `(lane%{ $x } * lane%{ $y })
  | `(lane%{ $x:laneExpr / $y:laneExpr }) => `(BitVec.sdiv (lane%{ $x }) (lane%{ $y }))
  | `(lane%{ $x:laneExpr + $y:laneExpr }) => `(lane%{ $x } + lane%{ $y })
  | `(lane%{ $x:laneExpr - $y:laneExpr }) => `(lane%{ $x } - lane%{ $y })
  | `(lane%{ $x:laneExpr >> $y:laneExpr }) => `(BitVec.sshiftRight (lane%{ $x }) (lane%{ $y } : Nat))
  | `(lane%{ $x:laneExpr << $y:laneExpr }) => `(BitVec.shiftLeft (lane%{ $x }) (lane%{ $y } : Nat))
  | `(lane%{ $x:laneExpr & $y:laneExpr }) => `(lane%{ $x } &&& lane%{ $y })
  | `(lane%{ $x:ident.$method:ident($y:laneExpr) }) => do
    match method.getId with
    | `wrapping_sub => `($x - lane%{ $y })
    | `wrapping_mul => `($x * lane%{ $y })
    | _ => Macro.throwErrorAt method "unsupported lane method"
  | `(lane%{ <i16 as Lane>::$f:ident($x:laneExpr, $y:laneExpr) }) =>
    `($f (lane%{ $x }) (lane%{ $y }))
  | `(lane%{ F::Lane::$f:ident($xs:laneExpr,*) }) => do
    let args ← xs.getElems.mapM fun v => `(lane%{ $v })
    `($f $args*)
  | `(lane%{ F::$f:ident($x:laneExpr) }) => `($f (lane%{ $x }))
  | `(lane%{ $f:ident::<$n:num>($xs:laneExpr,*) }) => do
    let args ← xs.getElems.mapM fun v => `(lane%{ $v })
    unless n.getNat < 256 do Macro.throwErrorAt n "expected an 8-bit immediate"
    match f.getId, args.toList with
    | `_mm256_srai_epi16, [x] => `(BitVec.sshiftRight $x $n)
    | `_mm256_shuffle_epi32, [_] | `_mm256_permute2x128_si256, [_, _] => `($f $n $args*)
    | _, _ => Macro.throwErrorAt f "unsupported immediate"
  | `(lane%{ $f:ident($xs:laneExpr,*) }) => do
    let args ← xs.getElems.mapM fun v => `(lane%{ $v })
    -- The lexer treats an unspaced receiver.method as a dotted name.
    if let .str parent method := f.getId then
      if !parent.isAnonymous then
        let x := mkIdentFrom f parent
        let y ← match args.toList with
          | [y] => pure y
          | _ => Macro.throwErrorAt f "expected a single method argument"
        match method with
        | "wrapping_sub" => return ← `($x - $y)
        | "wrapping_mul" => return ← `($x * $y)
        | _ => Macro.throwErrorAt f "unsupported lane method"
    `($f $args*)

end MlKem.Source
