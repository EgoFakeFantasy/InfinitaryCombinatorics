import Formalizations.CHBracket.SacksNames

/-!
# Reflecting the order of perfect-tree names

The domain of every earlier payment lies strictly below the new
real. Inclusion of branch sets supplies a new last input, leaving
the earlier inputs and their payments unchanged. The support marker
for an identity chart may be added densely.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

variable {D : Λ → Type} [∀ i, Inhabited (D i)] {s t u : WithTop Λ}
  {H : Type} [Preorder H] {Y : Type}
open Plan

namespace Half
variable {i : Λ} {p q : Plan D t} {a b : Half D i t}

open Trees

variable (h : NextCut i t)

include h in
theorem old_slot {j : Λ} {ν : OmegaOne} (mem : (j,ν) ∈ a.val.dom) :
    (j : WithTop Λ) < i :=
  WithTop.coe_lt_coe.mpr ((h.last _ (a.val.bounded j (a.val.active _ mem))).lt_of_ne
    fun e => a.property ν (by subst j; exact mem))

theorem past_pay (l : b.val.cut i ≤ a.val.cut i) (x : A Λ) (j : Λ) (ν : OmegaOne)
    (mem : (j,ν) ∈ a.val.dom) (lt : (j : WithTop Λ) < i) :
    a.val.pay j ν ((through D i).back l x) = b.val.pay j ν x := by
  let e := (through D i).mono l
  have k := pay_pull e x j ν ⟨⟨mem,lt⟩,WithTop.coe_lt_top _⟩
  change ((a.val.cut i).cut ⊤).pay j ν _ = ((b.val.cut i).cut ⊤).pay j ν x at k
  rwa [cut_pay _ (WithTop.coe_lt_top j),cut_pay _ (WithTop.coe_lt_top j),
    cut_pay _ lt,cut_pay _ lt] at k

include h in
theorem sacks_le (l : sacksName b ≤ sacksName a) (m : i ∈ b.val.supp) : b ≤ a := by
  have k : b.val.cut i ≤ a.val.cut i := l.1
  refine ⟨?_,?_,fun x => ?_⟩
  · intro j hj
    rcases (h.last _ (a.val.bounded _ hj)).eq_or_lt with e|e
    · exact e.symm ▸ m
    exact (Extends.supp k ⟨hj,WithTop.coe_lt_coe.mpr e⟩).1
  · rintro ⟨j,ν⟩ hj
    exact (Extends.dom k ⟨hj,old_slot h (a := a) hj⟩).1
  let y := (through D i).back k x
  obtain ⟨z,hz⟩ := ((fibre b).compare (through D i) (fibre a) k).mp l x (x i)
  rw [fibre_apply b x x (fun _ _ => rfl)] at hz
  let w := Function.update y i z
  have e : Prev i w y := fun _ lt => Function.update_of_ne lt.ne _ _
  refine ⟨w,?_,?_⟩
  · funext j
    rcases lt_trichotomy j i with lt|rfl|gt
    · exact (a.val.chart.prev.mpr e j lt).trans (prefix_f (a := a) (b := b) k x _ lt)
    · exact hz
    have absent (r : Plan D t) : j ∉ r.supp :=
      fun u => gt.not_ge (h.last _ (r.bounded _ u))
    rw [a.val.fixed j (absent _),b.val.fixed j (absent _)]
    exact (Function.update_of_ne gt.ne' _ _).trans
      (pull_fixed ((through D i).mono k)
        (fun u => gt.not_gt (WithTop.coe_lt_coe.mp u.1.2)) x)
  intro j ν hj
  have lt := old_slot h (a := a) hj
  exact (a.val.early j ν _ _ (fun r u => e r (u.trans_lt (WithTop.coe_lt_coe.mp lt)))).trans
    (past_pay (a := a) (b := b) k x _ _ hj lt)

include h in
theorem sacks_reflects (l : sacksName b ≤ sacksName a) : cone b ≤ cone a := by
  refine cone_le_of_dense fun r u => ?_
  have bd : ∀ j ∈ ({i} : Set Λ), (j : WithTop Λ) < t := fun _ e =>
    (mem_singleton_iff.mp e).symm ▸ h.lt
  let p := r.val.refine (countable_singleton i) bd ChartMap.identity (fun _ _ _ => rfl)
  let v : Half D i t := ⟨p,r.property⟩
  have vr : v ≤ r :=
    r.val.refine_le (countable_singleton i) bd ChartMap.identity (fun _ _ _ => rfl)
  exact ⟨v,vr,cone_mono (sacks_le h ((sacks_mono (vr.trans u)).trans l) (.inr rfl))⟩

end Half

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
