import MicroClass

/-! # KP in the union of the new hierarchy

The ambient collection instance includes the membership test in
the matrix. We separate off any extraneous outputs before bounding
their indices.

The model transfer below adapts YesMetaZFC, InnerModel/Jensen/Model,
at cce4b9748698ad67a1250d1e823a7f2bcf89574d (Apache-2.0). The domain,
collection bounds, separation and rudimentary closure use the new
hierarchy. -/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Fine
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
open InfinitaryCombinatorics.Jensen.Square

theoremₛ inside_coll (Z : M.Models ZF) {n} (φ : Delta0BinarySchema n)
    (ρ : Env M n) (X : M.Domain)
    (h : ∀ x, M.mem x X → ∃ y, Inside_d (pairs Z) y ∧ φ.toBinarySchema.denote ρ x y) :
    ∃ Y, Inside_d (pairs Z) Y ∧ ∀ x, M.mem x X →
      ∃ y, M.mem y Y ∧ φ.toBinarySchema.denote ρ x y := by
  let I := pairs Z
  let ψ : BinarySchema n := {
    code := closedₛ[by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed, φ.code.closed]]
      .conj (inside_m .newest) φ.code.erase }
  have read x y : ψ.denote ρ x y ↔ Inside_d I y ∧ φ.toBinarySchema.denote ρ x y := by
    simp only [schema_eval, ψ, Formula.satisfies_conj_iff, inside_sat_l I Z.1,
      Definitional.Term.eval_newest]
  obtain ⟨B,b⟩ := ZF.collection_exists_d Z ψ ρ X fun x t => by
    obtain ⟨y,a⟩ := h x t
    exact ⟨y,(read _ _).mpr a⟩
  obtainₛ A, r := ⟪y ∈ B | Inside_d(y)⟫ using I
  obtainₛ ω, hw := ⟪ωₛ[M]⟫
  obtain ⟨_,V,_,v,k⟩ := inside_bound Z hw (X := A) fun y m => ((r y).mp m).2
  refine ⟨V,v.marker hw,fun x t => ?_⟩
  obtain ⟨y,a,c⟩ := b x t
  obtain ⟨p,q⟩ := (read _ _).mp c
  exact ⟨y,k _ ((r y).mpr ⟨a,p⟩),q⟩

noncomputable def unionModel (Z : M.Models ZF) : Structure.{u} where
  Domain := {x : M.Domain // Inside_d (pairs Z) x}
  nonempty := by
    obtain ⟨e, he⟩ := KP.exists_empty (ZF.modelsKP Z)
    exact ⟨⟨e, inside_ordinal Z (Structure.IsOrdinal.of_no_members he)⟩⟩
  mem x y := M.mem x.val y.val

theoremₛ unionExt (Z : M.Models ZF) : Extensional (unionModel Z) := by
  refine ⟨fun a b h => Subtype.ext (Z.1.eq_of_same_members a.val b.val (fun x => ?_))⟩
  exact ⟨fun hx => (h ⟨x, Inside_d.transitive a.property hx⟩).mp hx,
    fun hx => (h ⟨x, Inside_d.transitive b.property hx⟩).mpr hx⟩

theoremₛ unionDelta (Z) {n} {φ} (hφ : φ.IsDelta0)
    (ρ : Env (unionModel Z) n) :
    Formula.satisfies ρ φ ↔ Formula.satisfies (image_env_l (M := unionModel Z) (N := M) Subtype.val ρ) φ :=
  delta0_image_l (M := unionModel Z) (N := M) Subtype.val (fun _ _ h => Subtype.ext h)
    (fun a y => ⟨fun h => ⟨⟨y, Inside_d.transitive a.property h⟩, h, rfl⟩, fun ⟨_, hx, he⟩ => he ▸ hx⟩) hφ ρ

theoremₛ unionSep (Z) .. (φ : Delta0UnarySchema n)
    (ρ) (X : (unionModel Z).Domain) :
    ∃ Y : (unionModel Z).Domain, ∀ x, (unionModel Z).mem x Y ↔
      (unionModel Z).mem x X ∧ φ.toUnarySchema.denote ρ x := by
  obtain_dep ⟨Y, hy, hY⟩ := inside_sep (M := M) Z φ (image_env_l (M := unionModel Z) (N := M) Subtype.val ρ)
    (fun i => by exact (ρ.bound i).property) X.property
  refine ⟨⟨Y, hy⟩, fun x => (hY x.val).trans (and_congr_right fun _ => ?_)⟩
  symm
  have h := unionDelta Z φ.delta0 (ρ.push x)
  rw [image_env_push_l (M := unionModel Z) (N := M) Subtype.val ρ x] at h
  simpa only [UnarySchema.denote_iff] using h

theoremₛ unionColl (Z) .. (φ : Delta0BinarySchema n)
    (ρ X)
    (ht : ∀ x, (unionModel Z).mem x X → ∃ y, φ.toBinarySchema.denote ρ x y) :
    ∃ Y : (unionModel Z).Domain, ∀ x, (unionModel Z).mem x X →
      ∃ y, (unionModel Z).mem y Y ∧ φ.toBinarySchema.denote ρ x y := by
  have tr x y : φ.toBinarySchema.denote ρ x y ↔
      φ.toBinarySchema.denote (image_env_l (M := unionModel Z) (N := M) Subtype.val ρ) x.val y.val := by
    have h := unionDelta Z φ.delta0 ((ρ.push x).push y)
    rw [image_env_push_l (M := unionModel Z) (N := M) Subtype.val (ρ.push x) y,
      image_env_push_l (M := unionModel Z) (N := M) Subtype.val ρ x] at h
    simpa only [BinarySchema.denote_iff] using h
  obtain_dep ⟨Y, hy, hY⟩ := inside_coll (M := M) Z φ (image_env_l (M := unionModel Z) (N := M) Subtype.val ρ) X.val (by
    intro x hx
    let z : (unionModel Z).Domain := ⟨x, Inside_d.transitive X.property hx⟩
    obtain ⟨y, hp⟩ := ht z hx
    exact ⟨y.val, y.property, (tr z y).mp hp⟩)
  refine ⟨⟨Y, hy⟩, fun x hx => ?_⟩
  obtain_dep ⟨y, hyY, hp⟩ := hY x.val hx
  let z : (unionModel Z).Domain := ⟨y, Inside_d.transitive hy hyY⟩
  exact ⟨z, hyY, (tr x z).mpr hp⟩

theoremₛ unionKP (Z : M.Models ZF) : (unionModel Z).Models KP := by
  let hKP := (ZF.modelsKP Z)
  let N := unionModel Z
  have hE := unionExt Z
  have same (x y : N.Domain) : (∀ z, N.mem z x ↔ N.mem z y) ↔ x.val = y.val := by
    change (∀ z : N.Domain, M.mem z.val x.val ↔ M.mem z.val y.val) ↔ _
    exact ⟨fun h => congrArg Subtype.val (hE.eq_of_same_members x y h), fun h => h ▸ (fun _ => Iff.rfl)⟩
  refine ⟨hE, fun s hs => ?_⟩
  rw [Structure.satisfiesSentence_iff]
  intro f
  cases hs with
  | extensionality =>
    simp only [Axioms.extensionality, Sentence.ofFormula, Formula.satisfies_forall_iff,
      Formula.satisfies_imp_iff, Formula.satisfies_iff_iff, Formula.satisfies_mem_iff,
      Formula.satisfies_extensionalEq_iff_eq hE]
    exact hE.eq_of_same_members
  | emptySet =>
    obtainₛ e, he := ⟪∅[M]⟫
    exact (Axioms.satisfies_emptySet_iff f).mpr
      ⟨⟨e, inside_ordinal Z (Structure.IsOrdinal.of_no_members he)⟩, fun z => he z.val⟩
  | pairing =>
    apply (Axioms.satisfies_pairing_iff f).mpr
    intro x y
    obtainₛ p, hp := ⟪{x.val, y.val}⟫
    refine ⟨⟨p, inside_closed Z .pair x.property y.property y.property hp⟩, fun z => ?_⟩
    exact (hp z.val).trans (or_congr (same z x).symm (same z y).symm)
  | union =>
    apply (Axioms.satisfies_union_iff f).mpr
    intro x
    obtainₛ y, hy := ⟪⋃x.val⟫
    refine ⟨⟨y, inside_closed Z .union x.property x.property x.property hy⟩, fun z => (hy z.val).trans ?_⟩
    exact ⟨fun ⟨a, ha, hz⟩ => ⟨⟨a, Inside_d.transitive x.property ha⟩, ha, hz⟩,
      fun ⟨a, ha, hz⟩ => ⟨a.val, ha, hz⟩⟩
  | foundation =>
    apply (Axioms.foundation_sat_iff_d f).mpr
    intro x hx
    obtain ⟨z, hz⟩ := hx
    obtain_dep ⟨a, ha, hm⟩ := KP.mem_minimal_exists_d hKP ⟨z.val, hz⟩
    exact ⟨⟨a, Inside_d.transitive x.property ha⟩, ha, fun z hz => hm z.val hz⟩
  | infinity =>
    apply (Axioms.satisfies_infinity_iff f).mpr
    obtainₛ ω, hω := ⟪ωₛ[M]⟫
    have hL := inside_ordinal Z (hω.isOrdinal hKP)
    refine ⟨⟨ω, hL⟩, ?_, fun x hx => ?_⟩
    · obtain_dep ⟨e, he, heω⟩ := hω.1.1
      exact ⟨⟨e, Inside_d.transitive hL heω⟩, fun z => he z.val, heω⟩
    · obtain_dep ⟨s, hs, hsω⟩ := hω.1.2 x.val hx
      refine ⟨⟨s, Inside_d.transitive hL hsω⟩, fun z => (hs z.val).trans (or_congr_right ?_), hsω⟩
      exact ⟨fun h v => h v.val, fun h => (same z x).mp h ▸ (fun _ => Iff.rfl)⟩
  | separation φ =>
    apply (Formula.satisfies_forallClosure_iff f (Axioms.Schema.separationCore φ.toUnarySchema)).mpr
    intro b
    balance [Iff.mpr, Axioms.Schema.separation_sat_iff_d, unionSep]
  | collection φ =>
    apply (Formula.satisfies_forallClosure_iff f (Axioms.Schema.collectionCore φ.toBinarySchema)).mpr
    intro b
    balance [Iff.mpr, Axioms.Schema.collection_sat_iff_d, unionColl]


end InfinitaryCombinatorics.Jensen.Fine
