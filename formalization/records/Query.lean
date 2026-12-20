import Bridge.BoxTest

/-! Run one of the four Boolean certificate checks from Bridge.BoxTest.
A rejected candidate alone has no implication about global controllability. -/
open GC.Cert

namespace QueryCLI

def usage : String :=
  "Usage\n" ++
  "  general  free|timed  e j  certificate\n" ++
  "  scalar n free|timed  e j  certificate\n" ++
  "Use positive dimension n. The box radius is j+1.\n" ++
  "For certificate use a natural number, cover a, or short R M c E."

def certificateCode : List String → Option ℕ
  | [s] => s.toNat?
  | ["cover",s] => coverCode <$> s.toNat?
  | ["short",r,m,c,e] => do
      return shortCode (← r.toNat?, ← m.toNat?, ← c.toNat?, ← e.toNat?)
  | _ => none

structure Request where
  valid : ℕ → Bool
  test : Query → Bool
  timed : Bool
  system : ℕ
  index : ℕ
  witness : ℕ

def parseArgs (v : ℕ → Bool) (b : Bool → Query → Bool) : List String → Option Request
  | mode :: e :: j :: cert => do
      let t ← match mode with
        | "free" => some false
        | "timed" => some true
        | _ => none
      return ⟨v, b t, t, ← e.toNat?, ← j.toNat?, ← certificateCode cert⟩
  | _ => none

def parse : List String → Option Request
  | "general" :: args => parseArgs generalValid boxTest args
  | "scalar" :: n :: args => do
      let some (k+1) := n.toNat? | none
      parseArgs (scalarValid k) (scalarBoxTest k) args
  | _ => none

def check (r : Request) : IO UInt32 := do
  let q := (r.system,r.index,r.witness)
  let j := r.index + 1
  let time := if r.timed then s!"[1/{j},{j}]" else "free"
  IO.println s!"e={r.system}  J={j}  time={time}  a={r.witness}"
  if !(r.valid r.system) then
    IO.println "INVALID system code"
    return 2
  if accept r.valid r.test q then
    IO.println "ACCEPTED exact transfer for every pair in this box"
    return 0
  IO.println "REJECTED this candidate only"
  return 1
end QueryCLI

def main (args : List String) : IO UInt32 := do
  match QueryCLI.parse args with
  | some r => QueryCLI.check r
  | none =>
    IO.eprintln QueryCLI.usage
    return 64
