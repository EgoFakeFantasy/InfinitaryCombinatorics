import InfinitaryCombinatorics.PCF.FiniteNormalCover
import InfinitaryCombinatorics.PCF.ClosedSmooth

/-!
# Putting every finite successor test in one progressive product

For Sh:805, Theorem 2.8. Include actual tail witnesses from the
pseudopower spectrum; a singleton at the global label is not itself
such a witness. Local and global coordinates are allowed to repeat.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {a : I → Cardinal.{u}} {μ δ τ : Cardinal.{u}} {n : ℕ}

/-- At the ordinary pseudopower cutoff the domain can always have
exactly the cofinality of the base. Every tail of this one domain
still sees the target as a possible cofinality. -/
theorem GammaRepresentable.cofinal_probe
    (h : GammaRepresentable μ (Order.succ μ.ord.cof) ℵ₀ τ) :
    ∃ (T : Type u) (b : T → Cardinal.{u}), #T = μ.ord.cof ∧
      (∀ t, (b t).IsRegular) ∧ (∀ t, μ.ord.cof < b t) ∧ (∀ t, b t < μ) ∧
      ∀ ξ < μ, OnSupport b {t | ξ < b t ∧ b t < μ} τ := by
  obtain ⟨hm,_,ht,T,b,J,hT,_,hr,hp,hb,hj,_,he,hc,_⟩ := h
  have hl : FactorLimit b μ := by
    refine ⟨aleph0_pos.trans_le hm.aleph0_le,fun ξ hξ => ?_⟩
    by_contra! hn
    exact hj.not_eventually_of_forall_not (fun t h => (hb t).not_ge (hn t h)) (he ξ hξ)
  have hsize := le_antisymm (Order.lt_succ_iff.mp hT) hl.cof_le
  refine ⟨T,b,hsize,hr,fun t => hsize.symm.trans_lt (hp t),hb,fun ξ hξ => ?_⟩
  obtain ⟨U,hu,hU⟩ := exists_ultrafilterDual_ideal_extending _ hj
  obtain ⟨s⟩ := strict_scale_of_tcf hr hc ht
  have he' : U.Eventually (fun t => ξ < b t ∧ b t < μ) :=
    hU _ (J.eventually_mono (he ξ hξ) fun t h => ⟨h,hb t⟩)
  exact ⟨U,hu,fun h => (hu.small_iff_not_eventually _).mp h he',
    tcf_of_scale _ ht ((s.withLargerIdeal _ hU).toScale hu.isProper)⟩

/-- All finite successor tests in one space. The maps g and r
distinguish the global tower and the towers at each local cut. -/
structure SuccessorProbes (a : I → Cardinal.{u}) (μ : Cardinal.{u})
    (k : Point δ → Cardinal.{u}) (g : Fin n → I) (r : Fin n → Point δ → I) : Prop where
  size : #I ≤ δ
  reg : ∀ i, (a i).IsRegular
  large : ∀ i, δ < a i
  top : ∀ j, a (g j) = finStep μ (j.val+1)
  row : ∀ j i, a (r j i) = finStep (max δ (k i)) (j.val+1)
  probe : ∀ j, ∀ ξ < μ, OnSupport a {i | ξ < a i ∧ a i < μ} (a (g j))

/-- Adjoin actual representations of all finite successors up to
the given bound. Only the lower bound on pp(μ) is needed. -/
theorem finite_successor_probes (hm : μ.IsSingular) (hδ : δ = μ.ord.cof)
    (k : Point δ → Cardinal.{u}) (hp : finStep μ n ≤ pseudopower μ) :
    ∃ (I : Type u) (a : I → Cardinal.{u}) (g : Fin n → I) (r : Fin n → Point δ → I),
      SuccessorProbes a μ k g r := by
  subst δ
  let δ := μ.ord.cof
  have hu : ℵ₀ ≤ δ := (isRegular_cof (isSuccLimit_ord hm.aleph0_le)).aleph0_le
  have hδ : δ < μ := hm.cof_ord_lt
  have hrep (j : Fin n) :
      GammaRepresentable μ (Order.succ δ) ℵ₀ (finStep μ (j.val+1)) := by
    rw [finStep_succ]
    apply (gammaRepresentable_succ_target_iff hm (le_finStep μ j.val)).mpr
    rw [ppGammaStrict_cof hm]
    exact (finStep_strictMono μ j.isLt).trans_le hp
  let X := ULift.{u} (Fin n)
  have hx : #X ≤ δ := mk_le_aleph0.trans hu
  choose T b ht hr hb _hμ hw using fun j : X => (hrep j.down).cofinal_probe
  let D (j : X) := Option (Point δ ⊕ T j)
  let v (j : X) : D j → Cardinal.{u}
    | none => finStep μ (j.down.val+1)
    | some (.inl i) => finStep (max δ (k i)) (j.down.val+1)
    | some (.inr t) => b j t
  let I := Σ j, D j
  let a (z : I) := v z.1 z.2
  let g (j : Fin n) : I := ⟨⟨j⟩,none⟩
  let r (j : Fin n) (i : Point δ) : I := ⟨⟨j⟩,some (.inl i)⟩
  have hreg : ∀ z, (a z).IsRegular := by
    rintro ⟨j,_|(i|t)⟩
    · exact finStep_regular hm.aleph0_le _
    · exact finStep_regular (hu.trans (le_max_left _ _)) _
    · exact hr j t
  refine ⟨I,a,g,r,?_,hreg,?_,fun _ => rfl,fun _ _ => rfl,?_⟩
  · have hD (j : X) : #(D j) ≤ δ := by
      rw [mk_option,mk_sum,lift_id,lift_id,mk_ord_toType,ht]
      change δ + δ + 1 ≤ δ
      rw [add_eq_self hu]
      exact (add_le_add le_rfl (one_le_aleph0.trans hu)).trans_eq (add_eq_self hu)
    rw [mk_sigma]
    exact (sum_le_mk_mul_iSup _).trans (mul_le_of_le hu hx (ciSup_le' hD))
  · rintro ⟨j,_|(i|t)⟩
    · exact hδ.trans (lt_finStep_succ _ _)
    · exact (le_max_left _ _).trans_lt (lt_finStep_succ _ _)
    · exact hb j t
  intro j ξ hξ
  let p (t : T ⟨j⟩) : I := ⟨⟨j⟩,some (.inr t)⟩
  exact ((onSupport_image_local p hreg _
    (fun t _ => ((mk_set_le _).trans_eq (ht ⟨j⟩)).trans_lt (hb _ t))).mpr
      (hw ⟨j⟩ ξ hξ)).mono (image_subset_iff.mpr fun _ hi => hi)

end InfinitaryCombinatorics.PCF
