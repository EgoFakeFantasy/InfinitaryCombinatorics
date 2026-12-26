import InfinitaryCombinatorics.StrongGuessing.Capacity
import InfinitaryCombinatorics.StrongGuessing.Codebook

/-! # A trial solving all targets on a coherent piece

Suppose every trial has a counterexample. For each capacity j,
remove the triples that answer the current counterexample incorrectly,
one test at a time. Encode answers to all these counterexamples in
parallel and apply club guessing once. Some capacity captures codes
on a long subrow. At that capacity there is a stage where no further
local triple is removed. The trial at that stage refutes its own
counterexample.
-/

noncomputable section
namespace InfinitaryCombinatorics.StrongGuessing
open Set Cardinal Ordinal PcfProject
universe u
variable {X : Type u} [LinearOrder X] [WellFoundedLT X] {κ : Cardinal.{u}}
variable {C A : X → Set X} {s t : Set X} {x y z : X}


def trial (e : Slots κ) (b : Book κ) (j t : Index κ)
    (K : Set (Height κ × Height κ × Height κ)) : Trial κ (Height κ) :=
  ⟨Slots.pool e j,K,fun w => b w j t⟩

theorem CapturesClubs.solve (hk : ℵ₀ ≤ κ) {b : Book κ} (surj : Function.Surjective b)
    {C : Height κ → Set (Height κ)} {S : Set (Height κ)} {δ : Ordinal.{u}}
    (c : SquareRows κ C) (h : CapturesClubs κ C S δ) :
    ∃ p : Trial κ (Height κ), Solves C S δ p := by
  by_contra no
  have fail (p : Trial κ (Height κ)) :
      ∃ a : Targets κ (Height κ), ¬ ∃ z ∈ S, Limit z ∧ C z ⊆ a.club ∧
        z ∈ StrictLimitPoints (p.marks (C z)) ∧ δ ≤ typeLT (p.marks (C z)) ∧
        p.successful (C z) a :=
    not_forall.mp (show ¬ Solves C S δ p from fun w => no ⟨p,w⟩)
  choose bad reject using fail
  let e := slots κ
  let test (j t : Index κ) (K : Set (Height κ × Height κ × Height κ)) :=
    {r : Height κ × Height κ × Height κ |
      (trial e b j t K).correct (bad (trial e b j t K)) r.1 r.2.1 r.2.2}
  let p (j t : Index κ) := trial e b j t (remaining (test j) t)
  obtain ⟨g,D,cd,low,sub,good⟩ := book_club hk surj (fun j t => bad (p j t))
  obtain ⟨z,m,l,k,r⟩ := h D cd
  have row := c.clubs.1 z l
  obtain ⟨j,u,su,acc,len,cap⟩ := Slots.capture e hk row r g (fun y n => low y (k n))
  have small := (Slots.small e j hk r.1).trans_eq (index_card κ).symm
  obtain ⟨t,stop⟩ := remaining_stable (test j) small
  have marked : u ⊆ (p j t).marks (C z) := by
    intro x hx
    obtain ⟨y,st⟩ := next_step row (su hx)
    have d := k st.2.1
    have xy := st.2.2.1
    refine ⟨y,g x,st,low y d x xy,cap x hx y st,?_⟩
    apply remaining_mem.mpr
    exact fun t' _ => good y d x xy j t'
  refine reject (p j t) ⟨z,m,l,k.trans (sub j t),strictLimitPoints_mono marked acc,
    len.trans (type_mono marked),?_⟩
  intro x y w a
  exact stop (x,y,w) ⟨a.1,a.2.2.1⟩ a.2.2.2

theorem SplitSquare.ostaszewski (hk : ℵ₀ ≤ κ) (ch : 2 ^ κ = Order.succ κ)
    (h : SplitSquare κ (Height κ)) : OstaszewskiSquare κ := by
  obtain ⟨_,surj⟩ := book_exists hk ch
  exact h.refine fun _ _ _ c g => CapturesClubs.solve hk surj c g


end InfinitaryCombinatorics.StrongGuessing
