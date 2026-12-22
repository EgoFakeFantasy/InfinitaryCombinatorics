import Formalizations.UniversalNull.Evaluation
import Formalizations.UniversalNull.Reverse

/-! The initial reverse reading in the prefix extension. The pure forest
and the label algebra are independent in A. Their copies in B need not
be independent. The construction produces a Boolean homomorphism fixing
both copies, without asking for a complete homomorphism. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Birth
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.Formalizations.UniversalNull.Insertion
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
variable {A B R S D V z b F G T x y a d t : M.Domain}

open InfinitaryCombinatorics.Formalizations.UniversalNull.Support
variable {C U Y H h : M.Domain}

section
variable (J : kpair_convention_l.Interpretation M)
set_predicate Shared_d / shared_m (A R B S z b C) in M using J :=
  ⟪C ⊆ A ∧ C ⊆ B ∧ b ∈ C ∧
    (∀ x ∈ C, ∀ y ∈ C, ∀ m, BooleanZF.meet_sat_d(A,R,x,y,m) →
      m ∈ C ∧ BooleanZF.meet_sat_d(B,S,x,y,m)) ∧
    ∀ x ∈ C, ∃ n ∈ C, BooleanZF.imp_sat_l(A,R,x,z,n) ∧ BooleanZF.imp_sat_l(B,S,x,z,n)⟫

set_predicate Product_d / product_m (A R z Y U) in M using J :=
  ⟪(∀ x ∈ Y, ∀ y ∈ U, ¬ Formula.satisfies_extensionalEq_iff_eq(x,z) →
    ¬ Formula.satisfies_extensionalEq_iff_eq(y,z) → ∀ d, BooleanZF.meet_sat_d(A,R,x,y,d) →
    ¬ Formula.satisfies_extensionalEq_iff_eq(d,z)) ∧
    ∀ a ∈ A, ¬ Formula.satisfies_extensionalEq_iff_eq(a,z) →
      ∃ q ∈ Y, ∃ u ∈ U, ∃ d, BooleanZF.meet_sat_d(A,R,q,u,d) ∧
        ¬ Formula.satisfies_extensionalEq_iff_eq(d,z) ∧ entry_sat_l(d,a,R)⟫

set_predicate Agreement_d / agreement_m (A R B S z Y U T) in M using J :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(T,A,B) ∧ entry_sat_l(z,z,T) ∧
    (∀ x y m i j k, entry_sat_l(x,i,T) → entry_sat_l(y,j,T) → entry_sat_l(m,k,T) →
      BooleanZF.meet_sat_d(A,R,x,y,m) → BooleanZF.meet_sat_d(B,S,i,j,k)) ∧
    (∀ x n i j, entry_sat_l(x,i,T) → entry_sat_l(n,j,T) → BooleanZF.imp_sat_l(A,R,x,z,n) →
      BooleanZF.imp_sat_l(B,S,i,z,j)) ∧
    (∀ x ∈ Y, entry_sat_l(x,x,T)) ∧ ∀ u ∈ U, entry_sat_l(u,u,T)⟫
end

variable (M : Structure.{u}) in
set_predicate Trigger_d / trigger_m (C z F) in M :=
  ⟪∀ x p, entry_sat_l(x,p,F) ↔ x ∈ C ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(x,z) ∧
    Formula.satisfies_extensionalEq_iff_eq(x,p)⟫

theoremₛ make_triggers (left : BooleanZF.Cba_d pairs A R z)
    (right : BooleanZF.Cba_d pairs B S z) (part : PositivePart_d M B S z D V)
    (hb : M.mem b D) (common : Shared_d pairs A R B S z b C) :
    ∃ F, Trigger_d M C z F ∧ Rules_d M A R z D V b F := by
  obtain ⟨ca,cb,bc,closed,_⟩ := common
  obtainₛ F,graph,read := ⟪x,y ∈ C | ¬ x = z ∧ x = y⟫ using pairs
  have tr : Trigger_d M C z F := by
    intro x y
    exact (read x y).trans ⟨fun h => ⟨h.1,h.2.2⟩,fun ⟨xc,n,e⟩ => ⟨xc,e ▸ xc,n,e⟩⟩
  refine ⟨F,tr,?_,⟨b,(tr b b).mpr ⟨bc,((part.1 b).mp hb).2,rfl⟩⟩,?_⟩
  · intro x p xp
    obtain ⟨xc,n,rfl⟩ := (tr x p).mp xp
    exact ⟨ca x xc,n,(part.1 x).mpr ⟨cb x xc,n⟩⟩
  intro x p y q xp yq r hr rp rq
  obtain ⟨xc,_,rfl⟩ := (tr x p).mp xp
  obtain ⟨yc,_,rfl⟩ := (tr y q).mp yq
  obtain_dep ⟨m,meet⟩ := left.meet x y (ca x xc) (ca y yc)
  obtain ⟨mc,mB⟩ := closed x xc y yc m meet
  obtain ⟨rb,rn⟩ := (part.1 r).mp hr
  have rm := (mB.2 r rb).mpr ⟨((part.2 r x).mp rp).2.2,((part.2 r y).mp rq).2.2⟩
  have mn : m ≠ z := fun eq => rn (right.order.antisymm r z rb right.bot_mem
    (eq ▸ rm) (right.bot_le r rb))
  exact ⟨m,m,(tr m m).mpr ⟨mc,mn,rfl⟩,
    (part.2 r m).mpr ⟨hr,(part.1 m).mpr ⟨mB.1,mn⟩,rm⟩,
    BooleanZF.meet_bounds_d pairs left.order meet⟩

theoremₛ fixes (right : BooleanZF.Cba_d pairs B S z) (common : Shared_d pairs A R B S z b C)
    (ev : Evaluation_d pairs A R B S z F G T)
    (tr : ∀ x, M.mem x C → x ≠ z → ent x x F ∨ ent x x G) :
    ∀ x, M.mem x C → ent x x T := by
  obtain ⟨ca,cb,_,_,neg⟩ := common
  obtain ⟨fn,zero,_,pres,lower⟩ := ev
  have le x (hx : M.mem x C) i (xi : ent x i T) : ent x i S := by
    by_cases eq : x = z
    · subst x
      exact right.bot_le i (fn.output_mem_of_pairMember xi)
    exact lower x x i (tr x hx eq) xi
  intro x hx
  obtain_dep ⟨n,hn,na,nb⟩ := neg x hx
  obtain_dep ⟨i,hi,xi⟩ := fn.2.2 x (ca x hx)
  obtain_dep ⟨j,hj,nj⟩ := fn.2.2 n (ca n hn)
  have ij := pres x n i j xi nj na
  obtain_dep ⟨m,meet⟩ := right.meet i n hi nb.1
  obtain ⟨mi,mn⟩ := BooleanZF.meet_bounds_d pairs right.order meet
  have mz := right.toBoolean_d.disjoint_l pairs hi meet.1 ij mi
    (right.order.trans m n j meet.1 nb.1 hj mn (le n hn j nj))
  have ix := (right.toBoolean_d.neg_test_l pairs hi (cb x hx) nb meet).mpr mz
  exact (right.order.antisymm i x hi (cb x hx) ix (le x hx i xi)) ▸ xi

theoremₛ agree (left : BooleanZF.Cba_d pairs A R z)
    (right : BooleanZF.Cba_d pairs B S z) (hb : b ≠ z) (top : ∀ p, M.mem p B → ent p b S)
    (forest : Shared_d pairs A R B S z b Y) (label : Shared_d pairs A R B S z b U)
    (prod : Product_d pairs A R z Y U) :
    ∃ T, Agreement_d pairs A R B S z Y U T := by
  obtain_dep ⟨D,V,part⟩ := positive_part Z B S z
  have bd := (part.1 b).mpr ⟨label.2.1 b label.2.2.1,hb⟩
  obtain_dep ⟨F,tf,f⟩ := make_triggers Z left right part bd forest
  obtain_dep ⟨G,tg,g⟩ := make_triggers Z left right part bd label
  have cross : Cross_d pairs A R z D V F G := by
    intro x p y q xp yq r _ _ _
    obtain ⟨hx,xn,_⟩ := (tf x p).mp xp
    obtain ⟨hy,yn,_⟩ := (tg y q).mp yq
    exact prod.1 x hx y hy xn yn
  obtain_dep ⟨T,ev⟩ := evaluate_in_model Z A R B S z D V b F G left right part bd top f g cross
  exact ⟨T,ev.1,ev.2.1,ev.2.2.1,ev.2.2.2.1,
    fixes Z right forest ev (fun x hx n => .inl ((tf x x).mpr ⟨hx,n,rfl⟩)),
    fixes Z right label ev (fun x hx n => .inr ((tg x x).mpr ⟨hx,n,rfl⟩))⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Birth
