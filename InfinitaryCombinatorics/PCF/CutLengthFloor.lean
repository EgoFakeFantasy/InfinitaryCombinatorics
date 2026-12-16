import InfinitaryCombinatorics.PCF.ThreeScaleCuts

/-!
# An actual exact cut reflects every coordinate cofinality floor
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

open OrdinalProduct
variable {I X : Type u} {J : Ideal I} {D : I → Ideal X} {E : Set I} {π : X → I}
  {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
  {s : ∀ i, Point (a i) → Section b} {τ ν χ : Cardinal.{u}}
  {f : Point τ → Section a} {α : Point τ} {z : Section a} {g : X → Ordinal.{u}}
  {L : Ideal X} {p : Point τ → Section b} {ρ : Cardinal.{u}}

/-- This also excludes a successor or zero inner cut when the
endpoint cofinalities are large. No ultrafilter is required. -/
theorem ScaleCut.cof_above (h : ScaleCut L p α g) (hs : RowScale L p)
    (hl : L.IsProper) (ha : L.Eventually fun x => ρ < (g x).cof) :
    ρ < Order.cof (Iio α) := by
  classical
  by_contra! hn
  obtain ⟨M,hM,hcard⟩ := Order.exists_cof_eq (Iio α)
  have step (i) : ∃ u : Ordinal.{u}, ρ < (g i).cof → u < g i ∧
      ∀ x ∈ M, ordinalRows p x.val i < g i → ordinalRows p x.val i < u := by
    by_cases hi : ρ < (g i).cof
    · let T := {x ∈ M | ordinalRows p x.val i < g i}
      have ht : #T < Order.cof (g i).ToType := by
        rw [Ordinal.cof_toType]
        exact ((mk_le_mk_of_subset (show T ⊆ M from inter_subset_left)).trans
          (hcard.le.trans hn)).trans_lt hi
      obtain ⟨b,hb⟩ := OrdinalProduct.bound_family ht
        (fun x : T => Ordinal.ToType.mk ⟨ordinalRows p x.val.val i,x.property.2⟩)
      refine ⟨(Ordinal.ToType.mk.symm b).val,fun _ =>
        ⟨(Ordinal.ToType.mk.symm b).property,?_⟩⟩
      intro x hx hlt
      have h' := Ordinal.ToType.mk.symm.strictMono (hb ⟨x,hx,hlt⟩)
      rw [OrderIso.symm_apply_apply] at h'
      exact h'
    exact ⟨0,fun h => (hi h).elim⟩
  choose d hd using step
  obtain ⟨y,hy⟩ := h.2 d (L.eventually_mono ha fun i hi => (hd i hi).1)
  obtain ⟨x,hx,hyx⟩ := hM y
  have hh : LtMod L d (ordinalRows p x.val) := by
    rcases hyx.eq_or_lt with rfl|hlt
    · exact hy
    exact hy.trans (hs.ord_inc hlt)
  exact hl.not_eventually_false (L.eventually_mono (L.eventually_and ha
    (L.eventually_and hh (h.1 x))) fun i hi =>
      hi.2.1.not_ge ((hd i hi.1).2 x hx hi.2.2).le)

end InfinitaryCombinatorics.PCF
