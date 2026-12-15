import InfinitaryCombinatorics.PCF.Localization
import InfinitaryCombinatorics.PCF.FullGeneratorSystem

/-!
# Localization for an approximating family of ultrafilters

No bound on the size of the approximating family, nor progressivity
of the sequence of its labels, is needed. All its members have a
common small support. We hit a prescribed generator while avoiding
each lower generator eventually in a directed order. The same label
is attained by a small Fubini sum of members of the family.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {A X : Type u} {a : A → Cardinal.{u}} {b : X → Cardinal.{u}}
  {κ τ : Cardinal.{u}} {T : Set A} {V : X → Ideal A} {S : Set X}

/-- Keep the chosen inner ultrafilters, not just their possible cofinalities. -/
theorem SmallOn.fubini (h : SmallOn b κ S τ)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, κ < a i)
    (hu : ∀ x, (V x).IsUltrafilterDual)
    (ht : ∀ x, HasTrueCofinality (frame a (V x)) (length (b x))) :
    ∃ Y ⊆ S, #Y ≤ κ ∧ ∃ D : Ideal Y, D.IsUltrafilterDual ∧
      HasTrueCofinality (frame (fun y : Y => b y.val) D) (length τ) ∧
      HasTrueCofinality (frame a (D.fubini fun y : Y => V y.val)) (length τ) := by
  obtain ⟨Y,hs,hy,ho⟩ := h
  have hb (x) : (b x).IsRegular := by
    obtain ⟨ν,hν,hc⟩ := ultra_tcf_indexed hr (hu x)
    exact unique_tcf _ hc (ht x) ▸ hν
  obtain ⟨_,D,hd,hc⟩ := (possible_restrict_iff hb Y).mpr ho
  exact ⟨Y,hs,hy,D,hd,hc,fubini_tcf hr (fun i => hy.trans_lt (hp i)) _
    (fun y : Y => hu y.val) (fun y => ht y.val) hd hc⟩

/-- Closure under small Fubini sums captures the limiting generator.
The common support, rather than the ambient type or the directed
order, controls the size of the sum. -/
theorem smallOn_of_generator_limit {B : Cardinal.{u} → Set A} {L : Type u}
    [Nonempty L] (S : L → Set X) (hne : ∀ l, (S l).Nonempty)
    (hd : ∀ l m, ∃ j, S j ⊆ S l ∩ S m)
    (hk : ℵ₀ ≤ κ) (hT : #T ≤ κ)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, κ < a i)
    (hprog : ∀ i, #A < a i) (hB : JechSystem a B)
    (hu : ∀ x, (V x).IsUltrafilterDual)
    (ht : ∀ x, HasTrueCofinality (frame a (V x)) (length (b x)))
    (hc : ∀ x, (V x).Eventually T) (he : ∀ x, (V x).Eventually (B τ))
    (hl : ∀ ν < τ, ∃ l, ∀ x ∈ S l, (V x).Small (B ν))
    (l₀ : L) : SmallOn b κ (S l₀) τ := by
  classical
  have hs (x) : Possible (fun i : T => a i.val) (b x) :=
    (possible_restrict_iff hr T).mpr
      ⟨V x,hu x,fun h => (hu x).not_small_and_compl_small T ⟨h,hc x⟩,ht x⟩
  choose c hmax using fun l => smallOn_maximum hk hT
    (fun i : T => hr i.val) (fun i => hp i.val) hs (hne l)
  obtain ⟨ν,⟨m,rfl⟩,hmin⟩ := Cardinal.lt_wf.has_min (range c)
    ⟨c l₀,mem_range_self _⟩
  have hup : c m ≤ τ := by
    obtain ⟨Y,_,_,D,hD,_,hct⟩ := SmallOn.fubini
      (show SmallOn b κ (S m) (c m) from (hmax m).1) hr hp hu ht
    have hj := hD.fubini _ (fun y : Y => hu y.val)
    have ho : OnSupport a (B τ) (c m) :=
      ⟨_,hj,fun h => hj.not_small_and_compl_small _ ⟨h,
        D.eventually_of_forall (fun y => he y.val)⟩,hct⟩
    exact Order.lt_succ_iff.mp ((below_iff_onSupport hr).mp (hB.generates τ).small _ ho)
  have eq (l) (hsub : S l ⊆ S m) : c l = c m :=
    le_antisymm ((hmax m).2
      ((show SmallOn b κ (S l) (c l) from (hmax l).1).mono hsub))
      (le_of_not_gt (hmin _ (mem_range_self _)))
  have htop : c m = τ := by
    apply hup.eq_or_lt.resolve_right
    intro hlt
    obtain ⟨l,hl'⟩ := hl _ hlt
    obtain ⟨j,hj⟩ := hd m l
    have hx : SmallOn b κ (S j) (c m) := eq j (hj.trans inter_subset_left) ▸
      (show SmallOn b κ (S j) (c j) from (hmax j).1)
    obtain ⟨Y,hy,_,D,hD,_,hct⟩ := hx.fubini hr hp hu ht
    apply ultra_generator hr hprog (hB.generates (c m)) (hD.fubini _ (fun y : Y => hu y.val)) hct
    exact D.eventually_of_forall fun y => hl' y.val (hj (hy y.property)).2
  obtain ⟨j,hj⟩ := hd m l₀
  have hj' := (eq j (hj.trans inter_subset_left)).trans htop
  exact hj' ▸ (show SmallOn b κ (S j) (c j) from (hmax j).1).mono (hj.trans inter_subset_right)

end InfinitaryCombinatorics.PCF
