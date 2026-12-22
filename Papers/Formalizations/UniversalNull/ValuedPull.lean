import Formalizations.UniversalNull.DenseState
import Formalizations.UniversalNull.Fibre

/-! Transport a probability, with its exact old real codes, to
the completion of a dense presentation of the forcing. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}

open InfinitaryCombinatorics.Formalizations.UniversalNull.Insertion
open InfinitaryCombinatorics.Formalizations.UniversalNull.Support
open InfinitaryCombinatorics.Formalizations.UniversalNull.Birth
variable {A B C E H J K Y U G S z F L W N O : M.Domain}

open InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
variable {I Q u v : M.Domain}

variable {o e : M.Domain}

theoremₛ carry_probability (left : BooleanZF.Cba_d pairs A R z)
    (right : BooleanZF.Cba_d pairs B S t) (bij : M.IsSetBijectionFromTo pairs h A B)
    (ord : ∀ a b x y, ent a x h → ent b y h → (ent x y S ↔ ent a b R))
    (prob : Probability_d pairs w A R z f) :
    ∃ g, Probability_d pairs w B S t g ∧ ∀ x y, ent x y h → ∀ r, ent x r f ↔ ent y r g := by
  obtain_dep ⟨P,space,fn⟩ := prob.1
  have zero := (left.order_iso_l pairs right.toBoolean_d bij ord).zero
  obtainₛ g,gn,graph := ⟪b ∈ B ↦ r ∈ P | ∃ a, entry_sat_l(a,b,h) ∧ entry_sat_l(a,r,f)⟫ using pairs
  case total =>
    intro b hb
    obtain_dep ⟨a,ha,ab⟩ := bij.2 b hb
    obtain_dep ⟨r,_,ar⟩ := fn.2.2 a ha
    exact ⟨r,a,ab,ar⟩
  case unique =>
    rintro b _ r s ⟨a,ab,ar⟩ ⟨x,xb,xs⟩
    exact fn.1.2 a r s ar ((bij.1.2 x a b xb ab) ▸ xs)
  case bound =>
    rintro b r _ ⟨a,_,ar⟩
    exact fn.output_mem_of_pairMember ar
  refine ⟨g,⟨⟨P,space,gn⟩,?_,?_⟩,?_⟩
  · intro b r br
    obtain_dep ⟨_,a,ab,ar⟩ := (graph b r).mp br
    obtain ⟨real,empty,one,pos⟩ := prob.2.1 a r ar
    refine ⟨real,fun eq => empty (bij.1.2 a z t (eq ▸ ab) zero),?_,
      fun ne => pos (fun eq => ne (bij.1.1.1.2 z b t (eq ▸ ab) zero))⟩
    intro high
    apply one
    intro x hx
    obtain_dep ⟨y,hy,xy⟩ := bij.1.1.2.2 x hx
    exact (ord x a y b xy ab).mp (high y hy)
  · intro x y c r s u xr ys cu meet join
    obtain_dep ⟨_,a,ax,ar⟩ := (graph x r).mp xr
    obtain_dep ⟨_,b,by',bs⟩ := (graph y s).mp ys
    obtain_dep ⟨_,d,dc,du⟩ := (graph c u).mp cu
    refine prob.2.2 a b d r s u ar bs du ⟨left.bot_mem,?_⟩ ⟨fn.input_mem_of_pairMember du,?_⟩
    · intro i hi
      obtain_dep ⟨j,hj,ij⟩ := bij.1.1.2.2 i hi
      exact (ord i z j t ij zero).symm.trans ((meet.2 j hj).trans
        (and_congr (ord i a j x ij ax) (ord i b j y ij by')))
    intro i hi
    obtain_dep ⟨j,hj,ij⟩ := bij.1.1.2.2 i hi
    exact (ord d i c j dc ij).symm.trans ((join.2 j hj).trans
      (and_congr (ord a i x j ax ij) (ord b i y j by' ij)))
  intro x y xy r
  refine ⟨fun xr => (graph y r).mpr ⟨bij.1.1.output_mem_of_pairMember xy,x,xy,xr⟩,?_⟩
  intro yr
  obtain_dep ⟨_,a,ay,ar⟩ := (graph y r).mp yr
  exact (bij.1.2 a x y ay xy) ▸ ar

section
variable (K₀ : kpair_convention_l.Interpretation M)
set_predicate ValuedPull_d / valuedPull_m (w X H C F A R z f) in M using K₀ :=
  ⟪∃ B S t h g, recompleted_sat_l(X,H,C,B,S,t) ∧
    Formula.satisfies_isBijectionFromTo_iff(h,A,B) ∧ BooleanZF.cbh_sat_l(A,R,z,B,S,t,h) ∧
    (∀ U W, entry_sat_l(U,W,h) ↔ U ∈ A ∧ rpull_sat_l(X,C,F,U,W)) ∧
    probability_sat_l(w,B,S,t,g) ∧
    ∀ U W, entry_sat_l(U,W,h) → ∀ r, entry_sat_l(U,r,f) ↔ entry_sat_l(W,r,g)⟫
end

theoremₛ valued_pull (ox : Cond_order_d M X H C) (oq : Cond_order_d M Q V Q)
    (map : Dmap_d X H C Q V Q F) (reg : Regular_d M Q V A R z)
    (alg : BooleanZF.Cba_d pairs A R z) (prob : Probability_d pairs w A R z f) :
    ValuedPull_d pairs w X H C F A R z f := by
  obtain_dep ⟨B,S,t,K,_,_,bijGraph,fam,ord,big,other,_,_,bij,_,graph⟩ :=
    Dmap_d.completion_l zf map ox oq
  have eq := Z.1.eq_of_same_members K A fun v => (other v).trans (reg.1 v).symm
  subst K
  have reflect U W Y Z' (uy : ent U Y bijGraph) (wz : ent W Z' bijGraph) :
      ent Y Z' S ↔ ent U W R := by
    have hu := bij.1.1.input_mem_of_pairMember uy
    have hw := bij.1.1.input_mem_of_pairMember wz
    have hy := bij.1.1.output_mem_of_pairMember uy
    have hz := bij.1.1.output_mem_of_pairMember wz
    have sub := (((graph U Y).mp uy).2).order_l map oq ((graph W Z').mp wz).2
      ((reg.1 U).mp hu) ((reg.1 W).mp hw)
    exact ((ord Y Z').trans (and_iff_right hy |>.trans (and_iff_right hz))).trans
      (sub.trans ((reg.2.2 U W).trans (and_iff_right hu |>.trans (and_iff_right hw))).symm)
  obtain_dep ⟨g,pg,preserve⟩ := carry_probability Z alg big bij reflect prob
  exact ⟨B,S,t,bijGraph,g,⟨fam,ord,big⟩,bij,alg.order_iso_l pairs big.toBoolean_d bij reflect,
    graph,pg,preserve⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
