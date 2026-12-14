import InfinitaryCombinatorics.PCF.FinitePcfRows
import InfinitaryCombinatorics.PCF.PcfCutClub

/-!
# From selector bounds to finite spectral rows

A set of rows of the same finite width is handled by finitely many
selectors. Reduce a single ultrafilter to one of their ranges before
transferring the true cofinality. This step is used at a stationary
set of cuts in Gitik–Schindler–Shelah, Sh:805, Theorem 2.6.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {X R I : Type u} {δ τ : Cardinal.{u}} {b : X → Cardinal.{u}}
  {L : R → Set X} {k : R → Cardinal.{u}}

/-- One member of a finite list of profiles on R already realizes
the given cofinality if their combined ranges contain every label.
The smallness assumption concerns the input domain, not |R|. -/
theorem Possible.finite_profiles {n : ℕ} (h : Possible b τ)
    (hr : ∀ x, (b x).IsRegular) (f : Fin n → R → Cardinal.{u})
    (hf : ∀ c r, (f c r).IsRegular) (hp : ∀ c r, #X < f c r)
    (hw : ∀ x, ∃ c r, b x = f c r) :
    ∃ c, Possible (f c) τ := by
  classical
  obtain ⟨_,U,hu,ht⟩ := h
  obtain ⟨c,_,hc⟩ := hu.exists_eventually_of_finset_cover
    (P := fun c x => ∃ r, b x = f c r) Finset.univ
    (U.eventually_of_forall (fun x => by
      obtain ⟨c,hc⟩ := hw x
      exact ⟨c,Finset.mem_univ _,hc⟩))
  let T := {x | ∃ r, b x = f c r}
  have ht' : OnSupport b T τ := ⟨U,hu,fun hn =>
    hu.not_small_and_compl_small _ ⟨hn,hc⟩,ht⟩
  choose p he using fun t : T => t.property
  have hh := (completePossible_aleph0_iff (fun t : T => hr t.val)).mpr
    ((possible_restrict_iff hr _).mpr ht')
  exact ⟨c,(hh.map p he (hf c) (fun r =>
    ((mk_subtype_le _).trans (mk_set_le T)).trans_lt (hp c r))).possible (hf c)⟩

/-- The high labels along a subfamily are allowed to be empty,
while the test selectors are total on all of R. -/
theorem finite_selector_bound {n : ℕ} (T U : Set R) (hTU : T ⊆ U)
    (hr : ∀ x, (b x).IsRegular) (hδ : #(⋃ r, L r) ≤ δ)
    (hb : ∀ r, δ < k r) (hu : ℵ₀ ≤ δ) (hs : ∀ r ∈ U, Order.succ (k r) ≤ pseudopower (k r))
    (hw : ∀ r ∈ T, Nonempty ({x // x ∈ L r ∧ k r < b x} ≃ Fin n))
    (hm : ∀ r ∈ T, ∀ x ∈ L r, b x ≤ pseudopower (k r))
    (h : ∀ f : U → Cardinal.{u},
      (∀ r, (f r).IsRegular ∧ k r.val < f r ∧ f r ≤ pseudopower (k r.val)) →
      ∀ ν, Possible f ν → ν ≤ τ) :
    ∀ ν, Possible (fun x : (⋃ r ∈ T, {x ∈ L r | k r < b x}) => b x.val) ν → ν ≤ τ := by
  classical
  let D := ⋃ r ∈ T, {x ∈ L r | k r < b x}
  have hle : #D ≤ δ := (mk_le_mk_of_subset
    (show D ⊆ ⋃ r, L r from iUnion₂_subset fun r _ =>
      (sep_subset _ _).trans (subset_iUnion L r))).trans hδ
  let e (r) (h : r ∈ T) := Classical.choice (hw r h)
  let f (c : Fin n) (r : U) :=
    if h : r.val ∈ T then b ((e r.val h).symm c).val else Order.succ (k r.val)
  have hg (c r) : (f c r).IsRegular ∧ k r.val < f c r ∧ f c r ≤ pseudopower (k r.val) := by
    by_cases h' : r.val ∈ T
    · simp only [f,dif_pos h']
      exact ⟨hr _,((e r.val h').symm c).property.2,
        hm r.val h' _ ((e r.val h').symm c).property.1⟩
    simp only [f,dif_neg h']
    exact ⟨isRegular_succ (hu.trans (hb r.val).le),Order.lt_succ _,hs r.val r.property⟩
  have hc (x : D) : ∃ c r, b x.val = f c r := by
    obtain ⟨r,hT,hx⟩ := mem_iUnion₂.mp x.property
    refine ⟨e r hT ⟨x.val,hx⟩,⟨r,hTU hT⟩,?_⟩
    simp only [f,dif_pos hT,Equiv.symm_apply_apply]
  intro ν hv
  obtain ⟨c,hc⟩ := hv.finite_profiles (fun x : D => hr x.val) f
    (fun c r => (hg c r).1) (fun c r => hle.trans_lt ((hb r.val).trans (hg c r).2.1)) hc
  exact h _ (hg c) _ hc

variable {k' : Point δ → Cardinal.{u}} {D : Set (Point δ)} {L' : Point δ → Set X}

/-- All low labels of a finite row at a singular cut fit inside a
strictly earlier cut. Simultaneously freeze this threshold and the
finite width of the remaining high part on a stationary subset. -/
theorem stationary_high_rows (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hg : StrictMono k') (h : ContinuousBelow k') (hk : ∀ i, δ < k' i)
    (hs : PcfProject.Stationary D) (hl : ∀ i ∈ D, Order.IsSuccLimit i)
    (hr : ∀ x, (b x).IsRegular) (hf : ∀ i, (L' i).Finite) :
    ∃ (β : Point δ) (n : ℕ) (T : Set (Point δ)), T ⊆ D ∧ PcfProject.Stationary T ∧
      ∀ i ∈ T, β < i ∧
        Nonempty ({x // x ∈ L' i ∧ k' i < b x} ≃ Fin n) ∧
        ∀ x ∈ L' i, k' β < b x → k' i < b x := by
  classical
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hc : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  have hcf := hc.trans_ne hu.ne'
  have step (i : Point δ) : ∃ j, i ∈ D → j < i ∧
      ∀ x ∈ L' i, k' j < b x → k' i < b x := by
    by_cases hi : i ∈ D
    · have hm := h.singular hg (hl i hi) hu (hk i)
      let Y := {x ∈ L' i | b x ≤ k' i}
      have hy : Y.Finite := (hf i).subset (sep_subset _ _)
      rcases Y.eq_empty_or_nonempty with he | hn
      · obtain ⟨j,hj,_⟩ := h _ (hl i hi) _ (aleph0_pos.trans (hu.trans (hk i)))
        refine ⟨j,fun _ => ⟨hj,fun x hx _ => lt_of_not_ge fun hle => ?_⟩⟩
        exact (show Y.Nonempty from ⟨x,hx,hle⟩).ne_empty he
      obtain ⟨y,hy',hmax⟩ := hy.toFinset.exists_max_image b
        ⟨hn.choose,hy.mem_toFinset.mpr hn.choose_spec⟩
      have hym : y ∈ Y := hy.mem_toFinset.mp hy'
      have hlt := hym.2.lt_of_ne fun e => hm.not_isRegular (e ▸ hr y)
      obtain ⟨j,hj,hby⟩ := h _ (hl i hi) _ hlt
      exact ⟨j,fun _ => ⟨hj,fun x hx hgt => lt_of_not_ge fun hle =>
        hgt.not_ge ((hmax x (hy.mem_toFinset.mpr ⟨hx,hle⟩)).trans hby.le)⟩⟩
    exact ⟨i,fun hi' => (hi hi').elim⟩
  choose f hf' using step
  obtain ⟨β,E,hE,hsE,hβ⟩ := exists_stationary_subset_eqOn_const_of_small_initial_segments
    hcf (smallInitialSegments_ord_toType_of_isRegular hd) hs (f := f)
    (fun i hi => (hf' i hi).1)
  have width (i) : ∃ n, Nonempty ({x // x ∈ L' i ∧ k' i < b x} ≃ Fin n) := by
    haveI : Finite {x // x ∈ L' i ∧ k' i < b x} :=
      ((hf i).subset (sep_subset _ (fun x => k' i < b x))).to_subtype
    exact Finite.exists_equiv_fin _
  choose w hw using width
  obtain ⟨n,T,hT,hsT,hn⟩ := exists_stationary_eqOn_const_of_small_codomain hcf
    (by simpa only [mk_nat,lift_aleph0,hc] using
      (Cardinal.lift_lt.mpr hu : Cardinal.lift.{0,u} ℵ₀ < Cardinal.lift.{0,u} δ)) w hsE
  refine ⟨β,n,T,fun _ h => hE (hT h),hsT,fun i hi => ?_⟩
  have he := hf' i (hE (hT hi))
  rw [hβ (hT hi)] at he
  have hwi := hw i
  rw [show w i = n from hn hi] at hwi
  exact ⟨he.1,hwi,he.2⟩

end InfinitaryCombinatorics.PCF
