import Formalizations.UniversalNull.Preservation

/-! Simultaneous refinement in §5. The old algebra is only closed under
binary meets. The index set is finite in the model, and there can be
arbitrarily many alternative approximants at each index. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Compression
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {A B S z F G I U E W K u v : M.Domain}

section
variable (M : Structure.{u})
set_predicate Covers_d / covers_m (A S B F i x) in M :=
  ⟪∀ y ∈ A, (∀ e ∈ B, entry_sat_l(i,e,F) → entry_sat_l(e,y,S)) → entry_sat_l(x,y,S)⟫

set_predicate Chosen_d / chosen_m (S B F I d) in M :=
  ⟪∀ i ∈ I, ∃ e ∈ B, entry_sat_l(i,e,F) ∧ entry_sat_l(d,e,S)⟫

set_predicate Refined_d / refined_m (A S z B F x I) in M :=
  ⟪(∀ i ∈ I, Covers_d(A,S,B,F,i,x)) →
    ∀ u ∈ B, ∀ r ∈ A, ¬ Formula.satisfies_extensionalEq_iff_eq(r,z) →
      entry_sat_l(r,u,S) → entry_sat_l(r,x,S) →
      ∃ d ∈ B, entry_sat_l(d,u,S) ∧ Chosen_d(S,B,F,I,d) ∧
        ∃ t ∈ A, ¬ Formula.satisfies_extensionalEq_iff_eq(t,z) ∧
          entry_sat_l(t,d,S) ∧ entry_sat_l(t,r,S)⟫
end

section
variable (J : kpair_convention_l.Interpretation M)
set_predicate MeetClosed_d / meetClosed_m (A S B) in M using J :=
  ⟪B ⊆ A ∧ ∀ x ∈ B, ∀ y ∈ B, ∀ d, BooleanZF.meet_sat_d(A,S,x,y,d) → d ∈ B⟫

set_predicate Simultaneous_d / simultaneous_m () bound in M using J :=
  ⟪∀ w A S z B F x I, Formula.satisfies_isOmega_iff(w) → BooleanZF.cba_sat_l(A,S,z) →
    MeetClosed_d(A,S,B) → x ∈ A → finite_sat_l(w,I) → refined_sat_l(A,S,z,B,F,x,I)⟫
end

theoremₛ one_piece (alg : BooleanZF.Cba_d pairs A S z) (sub : M.MemberSubset B A)
    (hx : M.mem x A) (hr : M.mem r A) (ne : r ≠ z) (rx : ent r x S)
    (cover : Covers_d M A S B F i x) :
    ∃ e, M.mem e B ∧ ent i e F ∧ ∃ m, BooleanZF.Meet_d pairs A S e r m ∧ m ≠ z := by
  obtain_dep ⟨n,neg⟩ := alg.imp r z hr alg.bot_mem
  apply Classical.byContradiction
  intro no
  have xn := cover n neg.1 fun e he ie => by
    have ea := sub e he
    obtain_dep ⟨m,meet⟩ := alg.meet e r ea hr
    have mz : m = z := Classical.byContradiction fun nz => no ⟨e,he,ie,m,meet,nz⟩
    exact (neg.adjoint_l pairs alg.order ea meet).mpr (mz ▸ alg.order.refl z alg.bot_mem)
  exact ne (alg.toBoolean_d.disjoint_l pairs hr hr neg (alg.order.refl r hr)
    (alg.order.trans r x n hr hx neg.1 rx xn))

theoremₛ simultaneous_in_model : Simultaneous_d pairs := by
  intro w A S z B F x I hw alg old hx small
  let η := ((((((Definable.nilEnv w).push A).push S).push z).push B).push F).push x
  let φ : UnarySchema 6 := {
    code := closedₛ refined_m (.bound 6) (.bound 5) (.bound 4) (.bound 3)
      (.bound 2) (.bound 1) .newest }
  have read Y : φ.denote η Y ↔ Refined_d M A S z B F x Y :=
    readₛ refined_sat_l M Z.1 (η.push Y) (.bound 6) (.bound 5) (.bound 4)
      (.bound 3) (.bound 2) (.bound 1) .newest
  apply (read I).mp
  refine ZF.finite_ind_l pairs zf hw φ η ?_ ?_ I small
  · intro Y empty
    apply (read Y).mpr
    intro _ u hu r hr ne ru _
    exact ⟨u,hu,alg.order.refl u (old.1 u hu),fun i hi => (empty i hi).elim,
      r,hr,ne,ru,alg.order.refl r hr⟩
  intro Y i W _ ih ins
  apply (read W).mpr
  intro covers u hu r hr ne ru rx
  obtain_dep ⟨e,he,ie,m,cut,nm⟩ := one_piece Z alg old.1 hx hr ne rx
    (covers i ((ins i).mpr (.inr rfl)))
  obtain_dep ⟨v,meet⟩ := alg.meet e u (old.1 e he) (old.1 u hu)
  have hv := old.2 e he u hu v meet
  obtain ⟨me,mr⟩ := BooleanZF.meet_bounds_d pairs alg.order cut
  obtain ⟨ve,vu⟩ := BooleanZF.meet_bounds_d pairs alg.order meet
  have mv := (meet.2 m cut.1).mpr ⟨me,alg.order.trans m r u cut.1 hr (old.1 u hu) mr ru⟩
  obtain_dep ⟨d,hd,dv,chosen,t,ht,nt,td,tm⟩ := (read Y).mp ih
    (fun j hj => covers j ((ins j).mpr (.inl hj))) v hv m cut.1 nm mv
    (alg.order.trans m r x cut.1 hr hx mr rx)
  refine ⟨d,hd,alg.order.trans d v u (old.1 d hd) meet.1 (old.1 u hu) dv vu,?_,
    t,ht,nt,td,alg.order.trans t m r ht cut.1 hr tm mr⟩
  intro j hj
  rcases (ins j).mp hj with prev | eq
  · exact chosen j prev
  exact ⟨e,he,eq.symm ▸ ie,alg.order.trans d v e (old.1 d hd) meet.1 (old.1 e he) dv ve⟩

def simultaneous : Sentence := ⟨simultaneous_m,simultaneous_m_freeClosed⟩

theoremₛ derives_simultaneous : Derives ZFC simultaneous := by
  apply FirstOrderSemantics.complete_l Values.extensionality
  intro N z
  rw [Structure.satisfiesSentence_iff]
  let J := kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))
  exact fun f => (simultaneous_sat_l J z.1 (⟨Fin.elim0,f⟩ : Env N 0)).mpr (simultaneous_in_model z)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Compression
