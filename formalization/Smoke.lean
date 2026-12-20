import Bridge.ShortExamples
import Bridge.Search
import Bridge.RecordedWord

/-! Executable checks at the interface between the input codes and the
Boolean test. The logical correctness proofs are in Bridge.Verifier. -/
open GC GC.Cert GC.Target Encodable

namespace Smoke
def integrator : System := (1,1,[[(1,1,[],[0])]])
def zeroField : System := (1,1,[[]])
def drift0 : Drift := [[]]
def malformed : System := (1,1,[[(1,0,[],[0])]])
def pairInt : System := (2,2,[[(1,1,[],[0])],[(1,1,[],[1])]])
def trial (w : Direct.Witness) : Bool :=
  Direct.trial true (Examples.escapeCode,0,Encodable.encode w)
def query : Query := (encode integrator,0,0)

-- Two normalized steps with duration 3 and control 2, starting from 0.
def stepResult : PV :=
  (execute (tick integrator) 10 1 [num 0,num 0]
    (chunks 1 [([num 2],num 3)])).1

def equalsNat (p : Pol) (n : ℕ) : Bool :=
  let r := evalFr [] [] p
  decide (r.1 = n * r.den)

def vertexCheck (N : ℕ) :=
  decide (checkAt 2000 [] [] (checks zeroField [num 0] [num 0] [num 0] 0 [] 4 N))

def constantCheck (k : ℕ) :=
  decide (passes (fun (_ _ : ℕ) => [num 1]) (k,[(0,[0])]))

-- This small test template emits x' = -e + u. It is used only to
-- check the evaluator and both number decoders.
def tiny : Template := [[(Formula.index,[])]]
def codes := compilePair (encode tiny) 3

-- A small decoding example. No claim of acceptance is made for it.
def one : Letter := ([],(Fr.nat 1,[]))
def table : Data := (1,[((0,[one]),[(2,4)]),((1,[one,one]),[(3,8)])])
def tableCode := encode table

open GC.Arithmetic Nat.Partrec

set_option synthInstance.maxSize 512 in
def tests : List (String × Bool × Bool) :=
  [("pinned negative coefficient",decide (Test.Codes.read (Test.Codes.pinCode 8 99)
     ((0:Fin 1),(0:Fin 3),(0:Fin 3)) = -99),true),
   ("unchanged nonleading coefficient",decide (Test.Codes.read (Test.Codes.pinCode 8 99)
     ((0:Fin 1),(0:Fin 3),(1:Fin 3)) = 1),true),
   ("template polynomial",decide (Formula.run (Formula.add (Formula.num 4)
     (Formula.mul Formula.index Formula.index)) 4 = 20),true),
   ("template natural maximum",decide (Formula.run (Formula.maximum (Formula.abs Formula.index)
     (Formula.num 6)) 8 = 8),true),
   ("scalar template decode",decide (Denumerable.ofNat Drift codes.1 = [[(-3,[])]]),true),
   ("general template decode",decide (Denumerable.ofNat System codes.2 =
     (1,1,[[(-3,1,[],[]),(1,1,[],[0])]])),true),
   ("positive search within 12 steps",decide (Code.evaln 12
     (Denumerable.ofNat Code (machine (encode Code.zero) 1)) 0 = some 0),true),
   ("constant negative search within 12 steps",(Code.evaln 12 (search (Code.const 1) 0) 0).isSome,false),
   ("valid integrator",generalValid (encode integrator),true),
   ("valid mixed cubic input",generalValid (encode Examples.escape),true),
   ("valid asymmetric input",generalValid Examples.asymCode,true),
   ("valid scalar integrator",scalarValid 0 Examples.integratorCode,true),
   ("zero denominator",generalValid (encode malformed),false),
   ("out-of-range control",generalValid (encode ((1,1,[[(1,1,[],[1])]]) : System)),false),
   ("no states",generalValid (encode ((0,1,[]) : System)),false),
   ("constant linear quadratic",scalarValid 0 (encode ([[(2,[]),(-1,[0]),(3,[0,0])]] : Drift)),true),
   ("cubic drift",scalarValid 0 (encode ([[(1,[0,0,0])]] : Drift)),false),
   ("last-coordinate embedding",decide (includeCode 0 (encode drift0) = encode integrator),true),
   ("family list decoding",decide (families tableCode = [(0,[one]),(1,[one,one])]),true),
   ("list piece bound",decide (pieces tableCode = 3),true),
   ("empty list piece bound",decide (pieces 0 = 0),true),
   ("malformed drift row count",scalarValid 1 (encode drift0),false),
   ("empty certificate",accept generalValid (generalTest false) query,false),
   ("one rejected candidate",reject generalValid (generalTest false) query,true),
   ("invalid input on failure side",reject generalValid (generalTest true) (encode malformed,0,0),false),
   ("scalar empty certificate",scalarTest 0 false (encode drift0,0,0),false),
   ("clock after two steps",equalsNat (atP stepResult 0) 3,true),
   ("integral after two steps",equalsNat (atP stepResult 1) 6,true),
   ("error exactly one",vertexCheck 0,false),
   ("strict margin at a vertex",vertexCheck 1,true),
   ("cell slack equality",constantCheck 1,false),
   ("cell with strict slack",constantCheck 2,true),
   ("example 4.1 free",accept generalValid (boxTest false)
     (Examples.escapeCode,0,899852526041764),true),
   ("example 4.1 clock singleton",accept generalValid (boxTest true)
     (Examples.escapeCode,0,899852526041764),true),
   ("scalar integrator all times in [1/2,2]",accept (scalarValid 0) (scalarBoxTest 0 true)
     (Examples.integratorCode,1,163686436),true),
   ("two inputs two states",accept generalValid (boxTest true)
     (encode pairInt,1,163686436),true),
   ("insufficient error allowance",trial (13,1,8,1),false),
   ("wrong diagonal coefficient",trial (13,1,7,2),false),
   ("no control amplitude",trial (13,0,8,2),false),
   ("tube equality",trial (11,1,8,2),false),
   ("rejected witness on valid input",reject generalValid (boxTest false)
     (Examples.escapeCode,0,shortCode (11,1,8,2)),true),
   ("invalid code excluded from failure",reject generalValid (boxTest false)
     (encode malformed,0,899852526041764),false),
   ("general cover tag",boxTest false (encode integrator,0,coverCode 0),false),
   ("larger timed box fails this certificate",accept (scalarValid 0) (scalarBoxTest 0 true)
     (Examples.integratorCode,2,163686436),false)]

def run : IO Unit := do
  for (name, actual, expected) in tests do
    unless actual == expected do
      throw <| IO.userError s!"{name} expected {expected}, received {actual}"
    IO.println s!"OK {name} ({actual})"
  IO.println s!"Executable checks passed ({tests.length})."

#eval run
end Smoke
