import Formalizations.UniversalNull.SampleChain

/-! Lift whole sample systems to a Boolean extension. The choice is
made once, before the samples, their filter or any frequency test.
All old votes are unchanged, even away from a set in the filter. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
variable {A B R S D V z b F G T x y a d t : M.Domain}

open InfinitaryCombinatorics.Formalizations.UniversalNull.Birth
variable {w U W X Y I J L H K Q P E C i j k l n f g h u v m p q r s : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

section
variable (K₀ : kpair_convention_l.Interpretation M)
set_predicate Inclusion_d / inclusion_m (A R z B S t h) in M using K₀ :=
  ⟪Formula.satisfies_isInjectionFromTo_iff(h,A,B) ∧ entry_sat_l(z,t,h) ∧
    (∀ x y a b, entry_sat_l(x,a,h) → entry_sat_l(y,b,h) → entry_sat_l(x,y,R) → entry_sat_l(a,b,S)) ∧
    ∀ x y a b, entry_sat_l(x,a,h) → entry_sat_l(y,b,h) → BooleanZF.imp_sat_l(A,R,x,z,y) →
      BooleanZF.imp_sat_l(B,S,a,t,b)⟫

set_predicate Lift_d / lift_m (B S t h F j V) in M using K₀ :=
  ⟪state_sat_l(B,S,t,V) ∧ ∀ U, entry_sat_l(j,U,F) →
    ∀ x y, entry_sat_l(x,y,h) → (x ∈ U ↔ y ∈ V)⟫
end

theoremₛ state_image_base (inc : Inclusion_d pairs A R z B S t h)
    (state : State_d pairs A R z U) :
    ∃ C, Base_d M B S t C ∧ ∀ y, M.mem y C ↔ M.mem y B ∧ ∃ x, M.mem x U ∧ ent x y h := by
  have fn := inc.1.1
  obtainₛ C,cut := ⟪y ∈ B | ∃ x ∈ U, entry_sat_l(x,y,h)⟫
  have send x y (xy : ent x y h) (xu : M.mem x U) :=
    (cut y).mpr ⟨fn.output_mem_of_pairMember xy,x,xu,xy⟩
  have image : Base_d M B S t C := by
    refine ⟨fun y hy => ((cut y).mp hy).1,?_,?_,?_⟩
    · intro tc
      obtain_dep ⟨_,x,xu,xt⟩ := (cut t).mp tc
      exact state.1.2.1 ((inc.1.2 x z t xt inc.2.1) ▸ xu)
    · obtain_dep ⟨x,xu⟩ := state.1.2.2.1
      obtain_dep ⟨y,_,xy⟩ := fn.2.2 x (state.1.1 x xu)
      exact ⟨y,send x y xy xu⟩
    intro a ac b bc
    obtain_dep ⟨_,x,xu,xa⟩ := (cut a).mp ac
    obtain_dep ⟨_,y,yu,yb⟩ := (cut b).mp bc
    obtain_dep ⟨d,du,dx,dy⟩ := state.1.2.2.2 x xu y yu
    obtain_dep ⟨r,_,dr⟩ := fn.2.2 d (state.1.1 d du)
    exact ⟨r,send d r dr du,inc.2.2.1 d x r a dr xa dx,inc.2.2.1 d y r b dr yb dy⟩
  exact ⟨C,image,cut⟩

theoremₛ state_image_iff (alg : Algebra_d pairs A R z)
    (inc : Inclusion_d pairs A R z B S t h) (state : State_d pairs A R z U)
    (vs : State_d pairs B S t V)
    (send : ∀ x y, ent x y h → M.mem x U → M.mem y V) :
    ∀ x y, ent x y h → (M.mem x U ↔ M.mem y V) := by
  have fn := inc.1.1
  intro x y xy
  refine ⟨fun h => send x y xy h,?_⟩
  intro yv
  apply Classical.byContradiction
  intro miss
  have xa := fn.input_mem_of_pairMember xy
  obtain_dep ⟨n,neg⟩ := alg.2.2.2.2.2.2 x xa
  obtain_dep ⟨m,_,nm⟩ := fn.2.2 n neg.1
  have nu := (state.2.2.2 x xa n neg).mpr miss
  have neg' := inc.2.2.2 x n y m xy nm neg
  exact (vs.2.2.2 y (fn.output_mem_of_pairMember xy) m neg').mp (send n m nm nu) yv

theoremₛ extend_one (hw : M.IsOmega w) (alg : Algebra_d pairs A R z)
    (larger : Algebra_d pairs B S t) (inc : Inclusion_d pairs A R z B S t h)
    (state : State_d pairs A R z U) :
    ∃ V, State_d pairs B S t V ∧ ∀ x y, ent x y h → (M.mem x U ↔ M.mem y V) := by
  obtain_dep ⟨C,image,cut⟩ := state_image_base Z inc state
  have fn := inc.1.1
  have send x y (xy : ent x y h) (xu : M.mem x U) :=
    (cut y).mpr ⟨fn.output_mem_of_pairMember xy,x,xu,xy⟩
  obtain_dep ⟨V,hv,cv,maxi⟩ := maximal Z hw image
  have vs := state_of_maximal Z larger hv maxi
  exact ⟨V,vs,state_image_iff Z alg inc state vs (fun x y xy hx => cv y (send x y xy hx))⟩

theoremₛ extend_panel (hw : M.IsOmega w) (alg : Algebra_d pairs A R z)
    (larger : Algebra_d pairs B S t) (inc : Inclusion_d pairs A R z B S t h)
    (panel : Panel_d pairs A R z J F) :
    ∃ G, Panel_d pairs B S t J G ∧ ∀ x y, ent x y h →
      ∀ j, M.mem j J → (Vote_d M F x j ↔ Vote_d M G y j) := by
  obtain_dep ⟨_,_,ff,states⟩ := panel
  obtainₛ Q,pow := ⟪𝒫(B)⟫
  let η := (((((Definable.nilEnv w).push B).push S).push t).push h).push F
  let φ : BinarySchema 5 := { code := closedₛ lift_m (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read j V : φ.denote η j V ↔ Lift_d pairs B S t h F j V :=
    readₛ lift_sat_l pairs Z.1 ((η.push j).push V)
      (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨G,fg,law⟩ := ZFC.uniformize_formula_l pairs Z φ η (X := J) (Y := Q) (by
    intro j hj
    obtain_dep ⟨U,_,ju⟩ := ff.2.2 j hj
    obtain_dep ⟨V,sv,keep⟩ := extend_one Z hw alg larger inc (states j U ju)
    exact ⟨V,(pow V).mpr sv.1.1,(read j V).mpr
      ⟨sv,fun W jw => (ff.1.2 j U W ju jw) ▸ keep⟩⟩)
  have spec j V e := (read j V).mp (law j V e)
  refine ⟨G,⟨Q,pow,fg,fun j V e => (spec j V e).1⟩,?_⟩
  intro x y xy j hj
  constructor
  · rintro ⟨U,ju,xu⟩
    obtain_dep ⟨V,_,jv⟩ := fg.2.2 j hj
    exact ⟨V,jv,((spec j V jv).2 U ju x y xy).mp xu⟩
  rintro ⟨V,jv,yv⟩
  obtain_dep ⟨U,_,ju⟩ := ff.2.2 j hj
  exact ⟨U,ju,((spec j V jv).2 U ju x y xy).mpr yv⟩

theoremₛ frequency_mono (trials : Trials_d pairs w J I L)
    (le : ∀ j, M.mem j J → Vote_d M F x j → Vote_d M G y j)
    (fr : Frequent_d pairs L F n x) : Frequent_d pairs L G n y := by
  obtain_dep ⟨W,wl,all⟩ := fr
  refine ⟨W,wl,?_⟩
  intro U uw Y cut
  have uj := (trials.1 U (trials.2.1.1 W wl U uw)).1
  obtainₛ X,slice := ⟪j ∈ U | vote_sat_l(F,x,j)⟫
  have sub : M.MemberSubset X Y := by
    intro j h
    obtain ⟨ju,vote⟩ := (slice j).mp h
    exact (cut j).mpr ⟨ju,le j (uj j ju) vote⟩
  obtain_dep ⟨D,dx,big⟩ := all U uw X slice
  obtainₛ E,ey := ⟪n × Y⟫ using pairs
  exact ⟨E,ey,CantorMass.trans Z big
    (CantorMass.product Z dx ey (CantorMass.refl Z n) (CantorMass.inc Z sub))⟩

section
variable (K₀ : kpair_convention_l.Interpretation M)
set_predicate Extension_d / extension_m () bound in M using K₀ :=
  ⟪∀ w A R z B S t h J F, Formula.satisfies_isOmega_iff(w) →
    algebra_sat_l(A,R,z) → algebra_sat_l(B,S,t) → Inclusion_d(A,R,z,B,S,t,h) →
    panel_sat_l(A,R,z,J,F) → ∃ G, panel_sat_l(B,S,t,J,G) ∧
      (∀ x y, entry_sat_l(x,y,h) → ∀ j ∈ J, vote_sat_l(F,x,j) ↔ vote_sat_l(G,y,j)) ∧
      ∀ I L, trials_sat_l(w,J,I,L) →
        (∀ x y, entry_sat_l(x,y,h) → ∀ n, frequent_sat_l(L,F,n,x) ↔ frequent_sat_l(L,G,n,y)) ∧
        ((∀ b ∈ B, ¬ Formula.satisfies_extensionalEq_iff_eq(b,t) →
          ∃ x ∈ A, ¬ Formula.satisfies_extensionalEq_iff_eq(x,z) ∧
            ∃ a, entry_sat_l(x,a,h) ∧ entry_sat_l(a,b,S)) →
          positive_sat_l(w,A,z,L,F) → positive_sat_l(w,B,t,L,G) ∧
            ∀ X, disjoint_sat_l(B,S,t,X) → Formula.satisfies_cardinalLessOrEqual_iff(X,w))⟫
end

theoremₛ extension_in_model : Extension_d pairs := by
  intro w A R z B S t h J F hw alg larger inc panel
  obtain_dep ⟨G,fg,keep⟩ := extend_panel Z hw alg larger inc panel
  refine ⟨G,fg,keep,?_⟩
  intro I L trials
  constructor
  · intro x y xy n
    exact ⟨frequency_mono Z trials (fun j hj => (keep x y xy j hj).mp),
      frequency_mono Z trials (fun j hj => (keep x y xy j hj).mpr)⟩
  intro dense positive
  have pg : Positive_d pairs w B t L G := by
    intro b hb ne
    obtain_dep ⟨x,hx,nx,a,xa,ab⟩ := dense b hb ne
    obtain_dep ⟨n,hn,fr⟩ := positive x hx nx
    refine ⟨n,hn,frequency_mono Z trials ?_ fr⟩
    intro j hj vote
    obtain_dep ⟨V,jv,av⟩ := (keep x a xa j hj).mp vote
    obtain_dep ⟨_,_,_,states⟩ := fg
    exact ⟨V,jv,(states j V jv).2.1 a av b hb ab⟩
  exact ⟨pg,chain_in_model Z w B S t J I L G hw larger fg trials pg⟩

def extension : Sentence := ⟨extension_m,extension_m_freeClosed⟩

theoremₛ derives_extension : Derives ZFC extension := by
  apply FirstOrderSemantics.complete_l Values.extensionality
  intro N z
  rw [Structure.satisfiesSentence_iff]
  let I₀ := kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))
  exact fun f => (extension_sat_l I₀ z.1 (⟨Fin.elim0,f⟩ : Env N 0)).mpr (extension_in_model z)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
