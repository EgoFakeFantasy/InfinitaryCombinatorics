import Formalizations.UniversalNull.UnaryRule
import Formalizations.UniversalNull.LaneBound

/-! Continuity and nonsingularity of the single-stream action, with
no independent random coordinates. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}
open RandomInput
variable {N O C e o u v : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
variable (hw : M.IsOmega w) (py : pow P w) (prod : M.IsCartesianProduct pairs X w P)
    (hN : M.mem N w) (pieces : Pieces_d pairs w P X N f)

include hw py hN pieces in
theoremₛ unary_regular (act : UnaryAction_d pairs w P f h) :
    RandomInput.Uniform_d M w h ∧ LocalBits_d M w P h := by
  obtain_dep ⟨m,hm,localRule⟩ := unary_rules Z hw py hN pieces
  have mw := (hw.isOrdinal kp).transitive.memberSubset hm
  constructor
  · intro n hn
    obtain_dep ⟨d,hd,_,md,bound⟩ := depth Z hw hn hm
    refine ⟨d,hd,?_⟩
    intro a b u v ab uv au
    have ha := act.1.input_mem_of_pairMember ab
    have hb := act.1.output_mem_of_pairMember ab
    obtain_dep ⟨i,hi,j,hj,law⟩ := localRule a b ha hb (act.2 a b ab)
    exact agreement_after Z hw (mw i hi) (mw j hj) hn (bound i hi)
      (law a b ha hb (agree_self _ _) (act.2 a b ab))
      (law u v (act.1.input_mem_of_pairMember uv) (act.1.output_mem_of_pairMember uv)
        (trim md au) (act.2 u v uv)) au
  refine ⟨m,hm,m,hm,?_⟩
  intro a ha k hk out
  obtain_dep ⟨b,hb,ab⟩ := act.1.2.2 a ha
  obtain_dep ⟨i,hi,j,hj,law⟩ := localRule a b ha hb (act.2 a b ab)
  have off : ¬ M.mem k j := fun h => out (((hw.isOrdinal kp).mem hm).transitive j hj k h)
  obtain_dep ⟨l,hl,eq⟩ := rule_copy Z (P := P) (a := a) (b := b) hw (mw i hi) (mw j hj) hk off
  exact ⟨l,hl,fun u v uv au => eq u v (law u v (act.1.input_mem_of_pairMember uv)
    (act.1.output_mem_of_pairMember uv) au (act.2 u v uv))⟩

include hw py pieces in
theoremₛ write_unary (act : UnaryAction_d pairs w P f h) (ha : M.mem a P) (hb : M.mem b P)
    (move : UnaryMove_d pairs w P f a b) : ent a b h := by
  obtain_dep ⟨c,hc,ac⟩ := act.1.2.2 a ha
  exact unique_move Z hw py pieces hc hb (act.2 a c ac) move ▸ ac

include hw py hN pieces in
theoremₛ unary_admissible (act : UnaryAction_d pairs w P f h)
    (inv : Pieces_d pairs w P X N g) (rev : ∀ k x l y, Point_d M g k x l y ↔ Point_d M f l y k x)
    (other : UnaryAction_d pairs w P g r) : Admissible_d pairs w P h r := by
  obtain ⟨u,first⟩ := unary_regular Z hw py hN pieces act
  obtain ⟨v,second⟩ := unary_regular Z hw py hN inv other
  refine local_admissible Z hw py ⟨act.1,other.1,?_,u,v⟩ first second
  intro x y
  constructor
  · intro xy
    exact write_unary Z hw py inv other (act.1.output_mem_of_pairMember xy)
      (act.1.input_mem_of_pairMember xy) (undo_move Z rev (act.2 x y xy))
  intro yx
  exact write_unary Z hw py pieces act (other.1.output_mem_of_pairMember yx)
    (other.1.input_mem_of_pairMember yx) (undo_move Z (fun i x j y => (rev j y i x).symm)
      (other.2 y x yx))

include hw py prod hN pieces in
theoremₛ unary_pair :
    ∃ g h r, Pieces_d pairs w P X N g ∧ (∀ k x j y, Point_d M g k x j y ↔ Point_d M f j y k x) ∧
      UnaryAction_d pairs w P f h ∧ UnaryAction_d pairs w P g r ∧ Admissible_d pairs w P h r := by
  obtain_dep ⟨g,inv,rev⟩ := reverse_pieces Z pieces
  obtain_dep ⟨h,act⟩ := unary_action Z hw py prod pieces
  obtain_dep ⟨r,other⟩ := unary_action Z hw py prod inv
  exact ⟨g,h,r,inv,rev,act,other,unary_admissible Z hw py hN pieces act inv rev other⟩

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate UnaryRealization_d / unaryRealization_m () bound in M using I₀ :=
  ⟪∀ w P X, Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isPowerSet_iff(P,w) →
    Formula.satisfies_isCartesianProduct_iff(X,w,P) →
    (∀ a ∈ P, ¬ Formula.satisfies_extensionalEq_iff_eq(a,w) →
      ∃ k ∈ w, ∃ x ∈ P, unary_sat_l(w,k,x,a)) ∧
    ∀ N ∈ w, ∀ f, pieces_sat_l(w,P,X,N,f) →
    ∃ g h r, pieces_sat_l(w,P,X,N,g) ∧ (∀ k x j y, point_sat_l(g,k,x,j,y) ↔ point_sat_l(f,j,y,k,x)) ∧
      unaryAction_sat_l(w,P,f,h) ∧ unaryAction_sat_l(w,P,g,r) ∧ admissible_sat_l(w,P,h,r)⟫

def unaryRealization : Sentence := ⟨unaryRealization_m,unaryRealization_m_freeClosed⟩

theoremₛ derives_unaryRealization : Derives ZFC unaryRealization := by
  apply Values.derive_on_countable_grounds
  intro N z _ _ η
  apply (unaryRealization_sat_l (pairing z) z.1 η).mpr
  intro w P X hw py prod
  exact ⟨fun _ ha ne => decode_input z hw py ha ne,
    fun _ hN _ pieces => unary_pair z hw py prod hN pieces⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
