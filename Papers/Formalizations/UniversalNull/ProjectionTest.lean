import Formalizations.UniversalNull.OldSections

/-! Projecting away the auxiliary inputs in the finite avoidance
argument. The two induction hypotheses are about separate tests.
No old approximation to their full intersection is assumed. -/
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

open CantorMass
variable {H Y C Q L O N : M.Domain}

section
variable (J : kpair_convention_l.Interpretation M)
set_predicate RowFit_d / rowFit_m (w P R j i H b) in M using J :=
  ⟪∃ F U, entry_sat_l(b,F,R) ∧ CantorMass.error_sat_l(w,P,j,U) ∧
    ∀ x, x ∉ U → (slice_sat_l(F,i,x) ↔ x ∈ H)⟫

set_predicate Above_d / above_m (w P I T l G b) in M using J :=
  ⟪∃ W Y, entry_sat_l(b,W,T) ∧ sectionMeet_sat_l(I,G,W,Y) ∧
    ¬ CantorMass.bound_sat_l(w,P,l,Y)⟫

set_predicate PositiveSection_d / positiveSection_m (w P I R T b) in M using J :=
  ⟪∃ F W X, entry_sat_l(b,F,R) ∧ entry_sat_l(b,W,T) ∧ sectionMeet_sat_l(I,F,W,X) ∧
    ¬ CantorMass.null_sat_l(w,P,X)⟫

set_predicate SingleTests_d / singleTests_m (w P B I R O) in M using J :=
  ⟪∀ j ∈ w, ∀ i ∈ I, ∀ H, allowed_sat_l(O,i,H) → CantorMass.clopen_sat_l(w,P,H) →
    ∀ Y, (∀ b, b ∈ Y ↔ b ∈ P ∧ RowFit_d(w,P,R,j,i,H,b)) → fromOld_sat_l(w,P,B,Y)⟫

set_predicate OldTests_d / oldTests_m (w P Q B I T O) in M using J :=
  ⟪∀ l ∈ w, ∀ G, Formula.satisfies_isFunctionFromTo_iff(G,I,Q) →
    (∀ i H, entry_sat_l(i,H,G) → allowed_sat_l(O,i,H) ∧ CantorMass.clopen_sat_l(w,P,H)) →
    ∀ Y, (∀ b, b ∈ Y ↔ b ∈ P ∧ Above_d(w,P,I,T,l,G,b)) → fromOld_sat_l(w,P,B,Y)⟫
end

theoremₛ slice_iff (fg : M.IsSetFunctionFromTo pairs G I Q) (ih : ent i H G) (x : M.Domain) :
    Slice_d M G i x ↔ M.mem x H :=
  ⟨fun ⟨Y,iy,hy⟩ => (fg.1.2 i Y H iy ih) ▸ hy,fun h => ⟨H,ih,h⟩⟩

theoremₛ fit_rows (hw : M.IsOmega w) (py : M.IsPowerSetOf P w)
    (old : Pieces_d pairs w P B) (fi : Finite_d pairs w I)
    (sing : SingleTests_d pairs w P B I R O) (hj : M.mem j w)
    (fg : M.IsSetFunctionFromTo pairs G I Q)
    (legal : ∀ i H, ent i H G → Allowed_d M O i H ∧ Clopen_d M w P H)
    (unique : ∀ b F L, ent b F R → ent b L R → F = L)
    (ap : M.MemberSubset A P) (pos : ¬ Null_d pairs w P A)
    (fit : ∀ b, M.mem b A → ∃ F, ent b F R ∧ Fits_d pairs w P j I F G)
    (hu : M.mem U B) (au : M.MemberSubset A U) :
    ∃ D, M.mem D B ∧ M.MemberSubset D U ∧ ¬ Null_d pairs w P D ∧
      ∃ X, Almost_d pairs w P D X ∧ ∀ b, M.mem b X → ∀ F, ent b F R → Fits_d pairs w P j I F G := by
  obtainₛ L,un := ⟪I ∪ P⟫
  obtainₛ N,graph,edge := ⟪i,b ∈ L | ∃ H, entry_sat_l(i,H,G) ∧ rowFit_sat_l(w,P,R,j,i,H,b)⟫ using pairs
  obtainₛ X,rows := ⟪b ∈ P | ∀ i ∈ I, entry_sat_l(i,b,N)⟫
  have each i (hi : M.mem i I) Y
      (cut : ∀ b, M.mem b Y ↔ M.mem b P ∧ ent i b N) : FromOld_d pairs w P B Y := by
    obtain_dep ⟨H,_,ih⟩ := fg.2.2 i hi
    apply sing j hj i hi H (legal i H ih).1 (legal i H ih).2 Y
    intro b
    apply (cut b).trans
    apply and_congr_right
    intro bp
    constructor
    · intro ib
      obtain_dep ⟨_,_,V,iv,h⟩ := (edge i b).mp ib
      exact (fg.1.2 i V H iv ih) ▸ h
    exact fun h => (edge i b).mpr ⟨(un i).mpr (.inl hi),(un b).mpr (.inr bp),H,ih,h⟩
  have ax : M.MemberSubset A X := by
    intro b hb
    obtain_dep ⟨F,bf,fits⟩ := fit b hb
    apply (rows b).mpr
    refine ⟨ap b hb,?_⟩
    intro i hi
    obtain_dep ⟨H,_,ih⟩ := fg.2.2 i hi
    obtain_dep ⟨V,ev,away⟩ := fits i hi
    exact (edge i b).mpr ⟨(un i).mpr (.inl hi),(un b).mpr (.inr (ap b hb)),H,ih,
      F,V,bf,ev,fun x hx => (away x hx).trans (slice_iff Z fg ih x)⟩
  obtain_dep ⟨D,hd,du,dx,C,_,cd,pc⟩ := refine_rows Z hw py old fi N each X rows A ax pos U hu au
  refine ⟨D,hd,du,fun nul => pc (null_sub Z nul cd),X,dx,?_⟩
  intro b bx F bf i hi
  obtain_dep ⟨_,_,H,ih,Y,V,by',ev,away⟩ := (edge i b).mp (((rows b).mp bx).2 i hi)
  have eq := unique b Y F by' bf
  subst Y
  exact ⟨V,ev,fun x hx => (away x hx).trans (slice_iff Z fg ih x).symm⟩

section
variable (J : kpair_convention_l.Interpretation M)
set_predicate ProjectionTest_d / projectionTest_m () bound in M using J :=
  ⟪∀ w P Q B I R T O A, Formula.satisfies_isOmega_iff(w) →
    Formula.satisfies_isPowerSet_iff(P,w) → Formula.satisfies_isPowerSet_iff(Q,P) →
    pieces_sat_l(w,P,B) → finite_sat_l(w,I) →
    (∀ b ∈ P, ∃ F, entry_sat_l(b,F,R)) →
    (∀ b F L, entry_sat_l(b,F,R) → entry_sat_l(b,L,R) → Formula.satisfies_extensionalEq_iff_eq(F,L)) →
    SingleTests_d(w,P,B,I,R,O) → OldTests_d(w,P,Q,B,I,T,O) →
    A ⊆ P → ¬ CantorMass.null_sat_l(w,P,A) →
    (∀ b ∈ A, ∃ F W X, data_sat_l(w,P,Q,I,R,T,b,F,W,X) ∧ ¬ CantorMass.null_sat_l(w,P,X)) →
    available_sat_l(w,P,Q,I,A,R,T,O) →
    ∃ D ∈ B, ¬ CantorMass.null_sat_l(w,P,D) ∧ ∃ Y,
      (∀ b, b ∈ Y ↔ b ∈ P ∧ PositiveSection_d(w,P,I,R,T,b)) ∧
      CantorMass.almost_sat_l(w,P,D,Y)⟫
end

theoremₛ projection_test_in_model : ProjectionTest_d pairs := by
  intro w P Q B I R T O A hw py pow old fi total uniq sing tests ap pos data avail
  obtain_dep ⟨k,_,l,hl,m,_,j,hj,_,_,_,est,G,C,fg,legal,ca,pc,good⟩ :=
    restricted_list_in_model Z w P Q I A R T O hw py pow fi ap pos data avail
  obtainₛ V,cut := ⟪b ∈ P | above_sat_l(w,P,I,T,l,G,b)⟫ using pairs
  have cp b h := ap b (ca b h)
  have cv : M.MemberSubset C V := by
    intro b h
    obtain_dep ⟨F,W,X,Y,d,_,_,meet,ny⟩ := good b h
    exact (cut b).mpr ⟨cp b h,W,Y,d.2.1,meet,ny⟩
  obtain_dep ⟨U,hu,uv,E,ec,eu,pe⟩ :=
    old_piece Z hw py old (tests l hl G fg legal V cut) cp pc cv
  obtain_dep ⟨D,hd,du,pd,X,dx,fits⟩ := fit_rows Z hw py old fi sing hj fg legal uniq
    (fun b h => cp b (ec b h)) pe (by
      intro b h
      obtain_dep ⟨F,_,_,_,d,_,fit,_⟩ := good b (ec b h)
      exact ⟨F,d.1,fit⟩) hu eu
  obtainₛ Y,read := ⟪b ∈ P | positiveSection_sat_l(w,P,I,R,T,b)⟫ using pairs
  have dv := almost_trans Z hw py (almost_incl Z hw P du) uv
  refine ⟨D,hd,pd,Y,read,almost_both Z hw py dx dv ?_⟩
  intro b bx bv
  obtain_dep ⟨bp,W,H,bw,meet,nh⟩ := (cut b).mp bv
  obtain_dep ⟨F,bf⟩ := total b bp
  obtainₛ L,orig := ⟪x ∈ W | ∀ i ∈ I, slice_sat_l(F,i,x)⟫
  have positive := ((est.2 F G W L H (fits b bx F bf) orig meet).2 nh).2
  exact (read b).mpr ⟨bp,F,W,L,bf,bw,orig,positive⟩

def projectionTest : Sentence := ⟨projectionTest_m,projectionTest_m_freeClosed⟩

theoremₛ derives_projectionTest : Derives ZFC projectionTest := by
  apply FirstOrderSemantics.complete_l Values.extensionality
  intro N z
  rw [Structure.satisfiesSentence_iff]
  let J := kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))
  exact fun f => (projectionTest_sat_l J z.1 (⟨Fin.elim0,f⟩ : Env N 0)).mpr
    (projection_test_in_model z)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Compression
