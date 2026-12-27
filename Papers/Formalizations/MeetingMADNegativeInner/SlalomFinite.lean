import Formalizations.MeetingMADNegativeInner.FiniteRamsey

/-! Internal finite cancellation and finite-alphabet Ramsey homogeneity.
Both use the same actual model-induction discipline as finite arity. -/
namespace Formalizations.MeetingMADNegativeInner
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport

universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

variable {w U : M.Domain}

/-- Equinumerous finite sets remain equinumerous after deleting one
point from each. -/
theoremₛ erase_finite_equinumerous (hw : M.IsOmega w)
    {P Q B D a b : M.Domain}
    (fin : Finite_d pairs w P) (eq : M.Equinumerous pairs P Q)
    (ha : M.mem a P) (hb : M.mem b Q)
    (eB : ∀ x, M.mem x B ↔ M.mem x P ∧ x ≠ a)
    (eD : ∀ x, M.mem x D ↔ M.mem x Q ∧ x ≠ b) :
    M.Equinumerous pairs B D := by
  obtain_dep ⟨s,hs,size⟩ := finite_ordinal_rep Z hw fin
  obtain_dep ⟨f,hf⟩ := size.symm zf pairs
  obtain_dep ⟨x,hx,_⟩ := hf.1.1.2.2 a ha
  obtain_dep ⟨n,_,sn⟩ := hw.exists_predecessor_of_mem_of_nonempty zf hs ⟨x,hx⟩
  have hn := (hw.isOrdinal kp).transitive s hs n sn.predecessor_mem
  have eb := erase_successor_size Z hw hn sn hs size ha eB
  have ed := erase_successor_size Z hw hn sn hs (size.trans zf pairs eq) hb eD
  exact (eb.symm zf pairs).trans zf pairs ed

variable (I : kpair_convention_l.Interpretation M) in
set_predicate CommonEraseAt_d / commonEraseAt_m (w A) in M using I :=
  ⟪∀ P Q B D, finite_sat_l(w,P) → Formula.satisfies_equinumerous_iff(P,Q) →
    A ⊆ P → A ⊆ Q →
    (∀ x, x ∈ B ↔ x ∈ P ∧ x ∉ A) →
    (∀ x, x ∈ D ↔ x ∈ Q ∧ x ∉ A) →
    Formula.satisfies_equinumerous_iff(B,D)⟫

/-- Removing any actual internally finite common subset from two
equinumerous finite sets preserves equinumerosity. -/
theoremₛ common_erase_finite (hw : M.IsOmega w) :
    ∀ A, Finite_d pairs w A → CommonEraseAt_d pairs w A := by
  let ρ := (Definable.nilEnv w).push w
  let φ : UnarySchema 1 := {code := closedₛ commonEraseAt_m (.bound 1) .newest}
  have read A : φ.denote ρ A ↔ CommonEraseAt_d pairs w A :=
    readₛ commonEraseAt_sat_l pairs Z.1 (ρ.push A) (.bound 1) .newest
  intro A fin
  apply (read A).mp
  apply ZF.finite_ind_l pairs zf hw φ ρ ?_ ?_ A fin
  · intro E empty
    apply (read E).mpr
    intro P Q B D _ eq _ _ eb ed
    have bp := Z.1.eq_of_same_members B P (fun x => (eb x).trans
      ⟨And.left,fun h => ⟨h,empty x⟩⟩)
    have dq := Z.1.eq_of_same_members D Q (fun x => (ed x).trans
      ⟨And.left,fun h => ⟨h,empty x⟩⟩)
    exact bp.symm ▸ dq.symm ▸ eq
  · intro S a A _ ih ins
    apply (read A).mpr
    intro P Q B D fp eq ap aq eb ed
    by_cases ha : M.mem a S
    · have same := Z.1.eq_of_same_members A S (fun x => (ins x).trans
          ⟨fun h => h.elim id (fun e => e.symm ▸ ha),Or.inl⟩)
      have h := (read S).mp ih
      subst A
      exact h P Q B D fp eq ap aq eb ed
    · have sp : M.MemberSubset S P := fun x hx => ap x ((ins x).mpr (Or.inl hx))
      have sq : M.MemberSubset S Q := fun x hx => aq x ((ins x).mpr (Or.inl hx))
      obtainₛ X,xlaw := ⟪x ∈ P | x ∉ S⟫
      obtainₛ Y,ylaw := ⟪x ∈ Q | x ∉ S⟫
      have eqXY := ((read S).mp ih) P Q X Y fp eq sp sq xlaw ylaw
      have fx := ZF.finite_subset_l pairs zf fp (fun x hx => ((xlaw x).mp hx).1)
      have ax : M.mem a X := (xlaw a).mpr ⟨ap a ((ins a).mpr (Or.inr rfl)),ha⟩
      have ay : M.mem a Y := (ylaw a).mpr ⟨aq a ((ins a).mpr (Or.inr rfl)),ha⟩
      have eraseB x : M.mem x B ↔ M.mem x X ∧ x ≠ a := by
        rw [eb x,xlaw x,ins x]
        exact ⟨fun h => ⟨⟨h.1,fun hs => h.2 (Or.inl hs)⟩,fun e => h.2 (Or.inr e)⟩,
          fun h => ⟨h.1.1,fun h' => h'.elim h.1.2 h.2⟩⟩
      have eraseD x : M.mem x D ↔ M.mem x Y ∧ x ≠ a := by
        rw [ed x,ylaw x,ins x]
        exact ⟨fun h => ⟨⟨h.1,fun hs => h.2 (Or.inl hs)⟩,fun e => h.2 (Or.inr e)⟩,
          fun h => ⟨h.1.1,fun h' => h'.elim h.1.2 h.2⟩⟩
      exact erase_finite_equinumerous Z hw fx eqXY ax ay eraseB eraseD

variable (I : kpair_convention_l.Interpretation M) in
set_predicate BaseColorAt_d / baseColorAt_m (w U T K) in M using I :=
  ⟪K ⊆ w → ∀ Y ∈ U, ∀ F,
    (∀ p, p ⊆ Y → Formula.satisfies_equinumerous_iff(T,p) →
      ∃ v ∈ K, entry_sat_l(p,v,F)) →
    ∃ V ∈ U, V ⊆ Y ∧ ∃ v ∈ w,
      ∀ p, p ⊆ V → Formula.satisfies_equinumerous_iff(T,p) →
        entry_sat_l(p,v,F)⟫

/-- Finite-alphabet homogenization for a relation total on the relevant
raw sets. The output color lies in omega; it belongs to the input
alphabet whenever there is a relevant raw set. This also covers the
degenerate empty-domain case, avoiding a hidden nonempty premise. -/
theoremₛ selective_finite_alphabet (hw : M.IsOmega w)
    (uf : FilterZF.Maximal_d (ℳ := M) w U) (ram : RawHomFinite_d pairs w U)
    {T} (tf : Finite_d pairs w T) :
    ∀ K, Finite_d pairs w K → BaseColorAt_d pairs w U T K := by
  let ρ := (((Definable.nilEnv w).push w).push U).push T
  let φ : UnarySchema 3 := {code := closedₛ baseColorAt_m (.bound 3) (.bound 2) (.bound 1) .newest}
  have read K : φ.denote ρ K ↔ BaseColorAt_d pairs w U T K :=
    readₛ baseColorAt_sat_l pairs Z.1 (ρ.push K) (.bound 3) (.bound 2) (.bound 1) .newest
  intro K fin
  apply (read K).mp
  apply ZF.finite_ind_l pairs zf hw φ ρ ?_ ?_ K fin
  · intro E empty
    apply (read E).mpr
    intro _ Y hY F total
    obtain_dep ⟨o,_,ho⟩ := hw.1.1
    exact ⟨Y,hY,fun _ h => h,o,ho,fun p hp he => by
      obtain_dep ⟨v,hv,_⟩ := total p hp he
      exact (empty v hv).elim⟩
  · intro L a K _ ih ins
    apply (read K).mpr
    intro kw Y hY F total
    obtainₛ C,law := ⟪p ∈ 𝒫(w) | entry_sat_l(p,a,F)⟫
    obtain_dep ⟨V,hV,vY,hom⟩ := ram T tf Y hY C
    rcases hom with yes | no
    · exact ⟨V,hV,vY,a,kw a ((ins a).mpr (Or.inr rfl)),
        fun p hp he => ((law p).mp (yes p hp he)).2⟩
    · have lsub : M.MemberSubset L w := fun x hx => kw x ((ins x).mpr (Or.inl hx))
      have tot p (hp : M.MemberSubset p V) (he : M.Equinumerous pairs T p) :
          ∃ v, M.mem v L ∧ Entry_d M p v F := by
        obtain_dep ⟨v,hv,pv⟩ := total p (fun x hx => vY x (hp x hx)) he
        rcases (ins v).mp hv with vl | va
        · exact ⟨v,vl,pv⟩
        · subst v
          exact (no p hp he ((law p).mpr
            ⟨fun x hx => uf.1.1 V hV x (hp x hx),pv⟩)).elim
      obtain_dep ⟨H,hH,hV',v,hv,hit⟩ := ((read L).mp ih) lsub V hV F tot
      exact ⟨H,hH,fun x hx => vY x (hV' x hx),v,hv,hit⟩

#print axioms erase_finite_equinumerous
#print axioms common_erase_finite
#print axioms selective_finite_alphabet
end Formalizations.MeetingMADNegativeInner
