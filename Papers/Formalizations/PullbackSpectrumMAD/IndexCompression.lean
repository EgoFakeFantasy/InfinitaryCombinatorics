import Formalizations.PullbackSpectrumMAD.Support

/-! Compression principles and inductive propagation of the cardinal index bound. -/
noncomputable section
open Set Cardinal
open scoped Cardinal

namespace PullbackSpectrumMAD
universe u

theorem ordinarySparse_of_sparseSupport {I L : Type u} {z : I → Set L}
    (hL : ℵ₀ < #L) (hs : SparseSupport z) : OrdinarySparse z := by
  intro D hD
  by_cases heq : #D = ℵ₀
  · have h := hs.2 D (heq.symm.le) (heq ▸ hL)
    simpa [heq, spectrumF_aleph0] using h
  · have hempty : {i : I | z i ⊆ D} = ∅ := by
      ext i
      constructor
      · intro hi
        have hle := Cardinal.mk_le_mk_of_subset hi
        rw [hs.1] at hle
        exact False.elim (heq (le_antisymm hD hle))
      · intro hi
        exact False.elim hi
    simp [hempty]

/-- Indexed Blass compression: every λ-indexed countable family on θ has
uncountably many rows packed inside one countable set. -/
def Compression (lam θ : Cardinal.{u}) : Prop :=
  ∀ (I L : Type u), #I = lam → #L = θ → ∀ z : I → Set L,
    (∀ i, #(z i) = ℵ₀) →
    ∃ D : Set L, #D ≤ ℵ₀ ∧ ℵ₀ < #{i : I | z i ⊆ D}

theorem ordinary_sparse_bound_of_compression {I L : Type u} {z : I → Set L}
    (hz : ∀ i, #(z i) = ℵ₀) (hs : OrdinarySparse z) (D : Set L)
    (hCP : Compression (Order.succ (Order.succ (#D))) (#D)) :
    #{i : I | z i ⊆ D} ≤ Order.succ (#D) := by
  classical
  by_contra hn
  let C : Set I := {i | z i ⊆ D}
  have hlt : Order.succ (#D) < #C := lt_of_not_ge hn
  let K := Quotient.out ((Order.succ (Order.succ (#D))) : Cardinal.{u})
  have hK : #K = Order.succ (Order.succ (#D)) := Cardinal.mk_out _
  obtain ⟨e⟩ := (Cardinal.le_def K C).mp (hK.trans_le (Order.succ_le_of_lt hlt))
  let z' : K → Set D := fun k => Subtype.val ⁻¹' z (e k).val
  have hz' : ∀ k, #(z' k) = ℵ₀ := by
    intro k
    let eq : z' k ≃ z (e k).val :=
      { toFun := fun x => ⟨x.val.val, x.property⟩
        invFun := fun x => ⟨⟨x, (e k).property x.property⟩, x.property⟩
        left_inv := fun x => Subtype.ext (Subtype.ext rfl)
        right_inv := fun x => Subtype.ext rfl }
    exact (Cardinal.mk_congr eq).trans (hz _)
  obtain ⟨E, hE, hlarge⟩ := hCP K D hK rfl z' hz'
  let E' : Set L := Subtype.val '' E
  have hE' : #E' = #E := Cardinal.mk_image_eq Subtype.val_injective
  let q : {k : K | z' k ⊆ E} → {i : I | z i ⊆ E'} := fun k => ⟨(e k).val, by
    intro x hx
    let xD : D := ⟨x, (e k).property hx⟩
    exact ⟨xD, k.property hx, rfl⟩⟩
  have hq : Function.Injective q := by
    intro a b hab
    have heq : (e a).val = (e b).val := congrArg (fun x => x.val) hab
    exact Subtype.ext (e.injective (Subtype.ext heq))
  have hsmall := hs E' (hE'.trans_le hE)
  exact (not_le_of_gt hlarge) ((Cardinal.mk_le_of_injective hq).trans hsmall)

/-- A countably cofinal singular cardinal can instead be handled by a ground
cofinal countable-cover table of size at most θ⁺, without assuming SCH. -/
theorem ordinary_sparse_bound_of_countable_cover {I L K : Type u} {z : I → Set L}
    (hs : OrdinarySparse z) (D : Set L) (hD : ℵ₀ ≤ #D)
    (V : K → Set L) (hK : #K ≤ Order.succ (#D))
    (hV : ∀ k, #(V k) ≤ ℵ₀)
    (hcover : ∀ i, z i ⊆ D → ∃ k, z i ⊆ V k) :
    #{i : I | z i ⊆ D} ≤ Order.succ (#D) := by
  have hsub : {i : I | z i ⊆ D} ⊆ ⋃ k, {i : I | z i ⊆ V k} := by
    intro i hi
    exact Set.mem_iUnion.mpr (hcover i hi)
  exact (Cardinal.mk_le_mk_of_subset hsub).trans
    (mk_iUnion_le_of_bound (hD.trans (Order.le_succ _)) hK
      (fun k => (hs (V k) (hV k)).trans (hD.trans (Order.le_succ _))))

/-- All uncountable-cofinality bounds follow from the earlier cardinal bounds:
a countable support is contained in a proper initial segment. -/
theorem ordinary_sparse_bound_of_smaller {I L : Type u} {z : I → Set L}
    (hz : ∀ i, #(z i) = ℵ₀) (D : Set L)
    (hcf : ℵ₀ < (#D).ord.cof)
    (hprev : ∀ E : Set L, ℵ₀ ≤ #E → #E < #D →
      #{i : I | z i ⊆ E} ≤ spectrumF (#E)) :
    #{i : I | z i ⊆ D} ≤ #D := by
  classical
  let θ : Cardinal.{u} := #D
  let T := θ.ord.ToType
  have hT : #T = θ := (Cardinal.mk_toType _).trans (Cardinal.card_ord θ)
  obtain ⟨e⟩ := Cardinal.eq.mp hT
  let q : T → L := fun t => (e t).val
  have hq : Function.Injective q := fun a b h => e.injective (Subtype.ext h)
  let V : T → Set L := fun t => q '' Set.Iio t
  have hV : ∀ t, #(V t) < θ := by
    intro t
    have hc := congrArg Ordinal.card (Ordinal.type_subrel (α := T) LT.lt t)
    rw [Ordinal.card_type] at hc
    have ht := Ordinal.typein_lt_type (α := T) LT.lt t
    rw [Ordinal.type_toType] at ht
    exact (Cardinal.mk_image_eq (s := Set.Iio t) hq).trans_lt
      (hc.trans_lt (Cardinal.lt_ord.mp ht))
  have hsub : {i : I | z i ⊆ D} ⊆ ⋃ t, {i : I | z i ⊆ V t} := by
    intro i hi
    let R : Set T := {t | q t ∈ z i}
    let qR : R → z i := fun t => ⟨q t, t.property⟩
    have hqR : Function.Injective qR := fun a b h =>
      Subtype.ext (hq (congrArg (fun y : z i => y.val) h))
    have hR : #R ≤ ℵ₀ := (Cardinal.mk_le_of_injective hqR).trans (hz i).le
    have hn : ¬ IsCofinal R := by
      intro hc
      have H := (Order.cof_le hc).trans hR
      rw [Ordinal.cof_toType] at H
      exact (not_le_of_gt hcf) H
    have hb : ∃ t : T, ∀ x : T, x ∈ R → x < t := by
      by_contra h
      apply hn
      intro t
      by_contra hnone
      apply h
      refine ⟨t, fun x hx => ?_⟩
      exact lt_of_not_ge (fun hxt => hnone ⟨x, hx, hxt⟩)
    obtain ⟨t, ht⟩ := hb
    apply Set.mem_iUnion.mpr
    refine ⟨t, ?_⟩
    intro x hx
    let y : D := ⟨x, hi hx⟩
    let a := e.symm y
    have he : q a = x := congrArg Subtype.val (e.apply_symm_apply y)
    refine ⟨a, ht a ?_, he⟩
    change q a ∈ z i
    rw [he]
    exact hx
  have hθ : ℵ₀ ≤ θ := hcf.le.trans (Ordinal.cof_ord_le _)
  have hbound : ∀ t, #{i : I | z i ⊆ V t} ≤ θ := by
    intro t
    by_cases h : ℵ₀ ≤ #(V t)
    · exact (hprev (V t) h (hV t)).trans
        ((spectrumF_le_succ _).trans (Order.succ_le_of_lt (hV t)))
    · have hempty : {i : I | z i ⊆ V t} = ∅ := by
        ext i
        constructor
        · intro hi
          exact False.elim (h ((hz i).symm.le.trans (Cardinal.mk_le_mk_of_subset hi)))
        · intro hi
          exact False.elim hi
      simp [hempty]
  exact (Cardinal.mk_le_mk_of_subset hsub).trans
    (mk_iUnion_le_of_bound hθ hT.le hbound)

/-- Countable sparsity suffices at every carrier whose smaller countable-cofinal
singulars satisfy the exact Blass compression threshold. -/
theorem sparseSupport_of_ordinarySparse_compression {I L : Type u} {z : I → Set L}
    (hz : ∀ i, #(z i) = ℵ₀) (hs : OrdinarySparse z)
    (hCP : ∀ θ : Cardinal.{u}, ℵ₀ < θ → θ < #L → θ.ord.cof = ℵ₀ →
      Compression (Order.succ (Order.succ θ)) θ) :
    SparseSupport z := by
  refine ⟨hz, ?_⟩
  have hmain : ∀ θ : Cardinal.{u}, θ < #L →
      ∀ D : Set L, #D = θ → ℵ₀ ≤ θ →
      #{i : I | z i ⊆ D} ≤ spectrumF θ := by
    intro θ
    refine wellFounded_lt.induction (C := fun θ : Cardinal.{u} => θ < #L →
      ∀ D : Set L, #D = θ → ℵ₀ ≤ θ →
      #{i : I | z i ⊆ D} ≤ spectrumF θ) θ ?_
    intro θ ih hθ D hD hinf
    subst θ
    rcases lt_or_eq_of_le hinf with hgt | heq
    · have hc : ℵ₀ ≤ (#D).ord.cof :=
        Ordinal.aleph0_le_cof_iff.mpr
          (Ordinal.one_lt_cof_iff.mpr (Cardinal.isSuccLimit_ord hinf))
      rcases lt_or_eq_of_le hc with hcf | hcf
      · apply (ordinary_sparse_bound_of_smaller hz D hcf ?_).trans (le_spectrumF _)
        intro E hEinf hElt
        exact ih (#E) hElt (hElt.trans hθ) E rfl hEinf
      · have h := ordinary_sparse_bound_of_compression hz hs D (hCP _ hgt hθ hcf.symm)
        simpa [spectrumF, hgt, hcf.symm] using h
    · have hDsmall : #D ≤ ℵ₀ := heq.symm.le
      simpa [← heq, spectrumF_aleph0] using hs D hDsmall
  intro D hD hlt
  exact hmain (#D) hlt D rfl hD

/-- Below ℵ_ω no smaller uncountable cardinal has countable cofinality. -/
theorem no_smaller_cfomega_alephOmega {θ : Cardinal.{u}}
    (hθ : ℵ₀ < θ) (hlt : θ < Cardinal.aleph Ordinal.omega0) :
    θ.ord.cof ≠ ℵ₀ := by
  obtain ⟨a, ha⟩ := Cardinal.mem_range_aleph_iff.mpr hθ.le
  rw [← ha] at hθ hlt ⊢
  obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp (Cardinal.aleph_lt_aleph.mp hlt)
  cases n with
  | zero =>
      simp [hn] at hθ
  | succ n =>
      have hr : (Cardinal.aleph a).IsRegular := by
        rw [hn, Nat.cast_succ]
        exact Cardinal.isRegular_aleph_add_one _
      rw [hr.cof_ord]
      exact ne_of_gt hθ

theorem sparseSupport_alephOmega_iff {I L : Type u} {z : I → Set L}
    (hL : #L = Cardinal.aleph Ordinal.omega0)
    (hz : ∀ i, #(z i) = ℵ₀) :
    SparseSupport z ↔ OrdinarySparse z := by
  have hbig : ℵ₀ < #L := by
    rw [hL, Cardinal.aleph0_lt_aleph]
    exact Ordinal.omega0_pos
  constructor
  · exact ordinarySparse_of_sparseSupport hbig
  · intro hs
    apply sparseSupport_of_ordinarySparse_compression hz hs
    intro θ hθ hlt hcf
    exact False.elim (no_smaller_cfomega_alephOmega hθ (hL ▸ hlt) hcf)

/-- The first jump is exactly the failure of Blass's indexed compression. -/
theorem indexS_alephOmega_iff_not_compression :
    IndexS (Cardinal.aleph Ordinal.omega0 : Cardinal.{u}) ↔
      ¬ Compression.{u} (Order.succ (Cardinal.aleph Ordinal.omega0)) (Cardinal.aleph Ordinal.omega0) := by
  classical
  let μ : Cardinal.{u} := Cardinal.aleph Ordinal.omega0
  have hμ : ℵ₀ < μ := Cardinal.aleph0_lt_aleph.mpr Ordinal.omega0_pos
  constructor
  · rintro ⟨z, hz⟩ hCP
    let I := Quotient.out ((Order.succ μ) : Cardinal.{u})
    let L := Quotient.out μ
    have hI : #I = Order.succ μ := Cardinal.mk_out _
    have hL : #L = μ := Cardinal.mk_out _
    have hs := ordinarySparse_of_sparseSupport (hL.symm ▸ hμ) hz
    obtain ⟨D, hD, hmany⟩ := hCP I L hI hL z hz.1
    exact (not_le_of_gt hmany) (hs D hD)
  · intro h
    by_contra hno
    apply h
    intro I L hI hL z hz
    by_contra hnot
    have hs : OrdinarySparse z := by
      intro D hD
      by_contra hm
      exact hnot ⟨D, hD, lt_of_not_ge hm⟩
    exact hno (indexS_of_types hI hL ((sparseSupport_alephOmega_iff hL hz).mpr hs))

end PullbackSpectrumMAD
