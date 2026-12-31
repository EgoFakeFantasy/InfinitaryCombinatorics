import Formalizations.UniversalNull.SampleExtension
import Formalizations.UniversalNull.Coordinates

/-! Dense conditions in the quotient carry a family of directed
bases. Extend each base at once to the regular-open completion. -/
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

variable (M : Structure.{u}) in
set_predicate Restricted_d / restricted_m (Q R V) in M :=
  ⟪∀ a b, entry_sat_l(a,b,V) ↔ a ∈ Q ∧ b ∈ Q ∧ entry_sat_l(a,b,R)⟫

theoremₛ restrict_order (alg : Algebra_d pairs A R z) (sub : M.MemberSubset Q A) :
    ∃ V, Restricted_d M Q R V ∧ Cond_order_d M Q V Q := by
  obtainₛ V,graph,edge := ⟪x,y ∈ Q | entry_sat_l(x,y,R)⟫ using pairs
  refine ⟨V,edge,fun x hx => (edge x x).mpr ⟨hx,hx,alg.1 x (sub x hx)⟩,?_,?_⟩
  · intro x y t hx hy ht xy yt
    exact (edge x t).mpr ⟨hx,ht,alg.2.1 x (sub x hx) y (sub y hy) t (sub t ht)
      ((edge x y).mp xy).2.2 ((edge y t).mp yt).2.2⟩
  intro x _ bad
  exact (KP.mem_irrefl_d kp Q ((edge x Q).mp bad).2.1).elim

theoremₛ finitary (alg : BooleanZF.Cba_d pairs B S t) : Algebra_d pairs B S t :=
  ⟨alg.order.refl,fun x hx y hy a ha => alg.order.trans x y a hx hy ha,
    fun x hx y hy => alg.order.antisymm x y hx hy,alg.bot_mem,alg.bot_le,
    fun a ha b hb => alg.meet a b ha hb,fun a ha => alg.imp a t ha alg.bot_mem⟩

theoremₛ extend_directed (hw : M.IsOmega w) (res : Restricted_d M Q R V)
    (reg : Regular_d M Q V B S t) (big : BooleanZF.Cba_d pairs B S t)
    (base : Base_d M A R z W) (sub : M.MemberSubset W Q) :
    ∃ Y, State_d pairs B S t Y ∧ ∀ x, M.mem x W → ∀ b, M.mem b B → M.mem x b → M.mem b Y := by
  obtainₛ C,cut := ⟪b ∈ B | ∃ x ∈ W, x ∈ b⟫
  have old : Base_d M B S t C := by
    refine ⟨fun b hb => ((cut b).mp hb).1,?_,?_,?_⟩
    · intro bad
      obtain_dep ⟨_,x,_,xt⟩ := (cut t).mp bad
      exact reg.2.1 x xt
    · obtain_dep ⟨x,hx⟩ := base.2.2.1
      have top := (reg.1 Q).mpr ⟨fun y hy => ⟨hy,proper Z hy⟩,fun _ _ _ h _ => h.1,
        fun _ h _ _ => h⟩
      exact ⟨Q,(cut Q).mpr ⟨top,x,hx,sub x hx⟩⟩
    intro b bc c cc
    obtain_dep ⟨hb,x,hx,xb⟩ := (cut b).mp bc
    obtain_dep ⟨hc,y,hy,yc⟩ := (cut c).mp cc
    obtain_dep ⟨a,ha,ax,ay⟩ := base.2.2.2 x hx y hy
    obtain_dep ⟨d,meet⟩ := big.meet b c hb hc
    have down v u (hv : M.mem v B) (hu : M.mem u W) (uv : M.mem u v) (au : ent a u R) :=
      ((reg.1 v).mp hv).2.1 u a (sub u hu)
        ⟨sub a ha,proper Z (sub a ha),(res a u).mpr ⟨sub a ha,sub u hu,au⟩⟩ uv
    have ad := (ropen_meet_values_l zf reg.1 reg.2.2 big.toBoolean_d hb hc meet a).mpr
      ⟨down b x hb hx xb ax,down c y hc hy yc ay⟩
    exact ⟨d,(cut d).mpr ⟨meet.1,a,ha,ad⟩,BooleanZF.meet_bounds_d pairs big.order meet⟩
  obtain_dep ⟨Y,baseY,cy,maxi⟩ := maximal Z hw old
  exact ⟨Y,state_of_maximal Z (finitary Z big) baseY maxi,
    fun x hx b hb xb => cy b ((cut b).mpr ⟨hb,x,hx,xb⟩)⟩

section
variable (K₀ : kpair_convention_l.Interpretation M)
set_predicate PreservesVotes_d / preservesVotes_m (B S t F j Y) in M using K₀ :=
  ⟪state_sat_l(B,S,t,Y) ∧ ∀ x, vote_sat_l(F,x,j) → ∀ b ∈ B, x ∈ b → b ∈ Y⟫

set_predicate CompletedPanel_d / completedPanel_m (w Q R J I L F) in M using K₀ :=
  ⟪∃ V B S t G, restricted_sat_l(Q,R,V) ∧ cond_order_sat_l(Q,V,Q) ∧
    regular_sat_l(Q,V,B,S,t) ∧ BooleanZF.cba_sat_l(B,S,t) ∧ panel_sat_l(B,S,t,J,G) ∧
    (∀ j Y, entry_sat_l(j,Y,G) → PreservesVotes_d(B,S,t,F,j,Y)) ∧
    trials_sat_l(w,J,I,L) ∧ Samples.positive_sat_l(w,B,t,L,G) ∧
    ∀ X, disjoint_sat_l(B,S,t,X) → Formula.satisfies_cardinalLessOrEqual_iff(X,w)⟫
end

theoremₛ panel_on_quotient (hw : M.IsOmega w) (res : Restricted_d M Q R V)
    (reg : Regular_d M Q V B S t) (big : BooleanZF.Cba_d pairs B S t)
    (panel : Panel_d pairs A R z J F)
    (live : ∀ j, M.mem j J → ∀ x, Vote_d M F x j → M.mem x Q) :
    ∃ G, Panel_d pairs B S t J G ∧ ∀ j Y, ent j Y G → PreservesVotes_d pairs B S t F j Y := by
  obtain_dep ⟨_,_,ff,states⟩ := panel
  obtainₛ K,pow := ⟪𝒫(B)⟫
  let η := ((((Definable.nilEnv w).push B).push S).push t).push F
  let φ : BinarySchema 4 := {
    code := closedₛ preservesVotes_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read j Y : φ.denote η j Y ↔ PreservesVotes_d pairs B S t F j Y :=
    readₛ preservesVotes_sat_l pairs Z.1 ((η.push j).push Y)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨G,fg,law⟩ := ZFC.uniformize_formula_l pairs Z φ η (X := J) (Y := K) (by
    intro j hj
    obtain_dep ⟨W,_,jw⟩ := ff.2.2 j hj
    obtain_dep ⟨Y,sy,keep⟩ := extend_directed Z hw res reg big (states j W jw).1
      (fun x hx => live j hj x ⟨W,jw,hx⟩)
    refine ⟨Y,(pow Y).mpr sy.1.1,(read j Y).mpr ⟨sy,?_⟩⟩
    rintro x ⟨U,ju,xu⟩
    exact keep x ((ff.1.2 j U W ju jw) ▸ xu))
  have spec j Y jy := (read j Y).mp (law j Y jy)
  have pg : Panel_d pairs B S t J G := ⟨K,pow,fg,fun j Y jy => (spec j Y jy).1⟩
  exact ⟨G,pg,spec⟩

theoremₛ complete_panel (hw : M.IsOmega w) (alg : Algebra_d pairs A R z)
    (sub : M.MemberSubset Q A) (trials : Trials_d pairs w J I L) (panel : Panel_d pairs A R z J F)
    (live : ∀ j, M.mem j J → ∀ x, Vote_d M F x j → M.mem x Q)
    (freq : ∀ x, M.mem x Q → ∃ n, M.mem n w ∧ Frequent_d pairs L F n x) :
    CompletedPanel_d pairs w Q R J I L F := by
  obtain_dep ⟨V,res,O⟩ := restrict_order Z alg sub
  obtain_dep ⟨B,S,t,fam,empty,ord,big⟩ := ropen_completion_l zf O
  have reg : Regular_d M Q V B S t := ⟨fam,empty,ord⟩
  obtain_dep ⟨G,pg,spec⟩ := panel_on_quotient Z hw res reg big panel live
  obtain_dep ⟨_,_,fg,_⟩ := (show Panel_d pairs B S t J G from pg)
  have pos : Positive_d pairs w B t L G := by
    intro b hb ne
    obtain_dep ⟨x,xb⟩ := nonempty_open Z reg ne
    obtain_dep ⟨n,hn,fr⟩ := freq x ((((fam b).mp hb).1 x xb).1)
    refine ⟨n,hn,frequency_mono Z trials ?_ fr⟩
    intro j hj vote
    obtain_dep ⟨Y,_,jy⟩ := fg.2.2 j hj
    exact ⟨Y,jy,(spec j Y jy).2 x vote b hb xb⟩
  exact ⟨V,B,S,t,G,res,O,reg,big,pg,spec,trials,pos,
    chain_in_model Z w B S t J I L G hw (finitary Z big) pg trials pos⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
