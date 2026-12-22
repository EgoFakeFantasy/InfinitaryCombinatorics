import Formalizations.UniversalNull.TrialAccuracy

/-! Combining the two sides of one Boolean decision. Trials for the
two sides are automatically disjoint in the full panel, even if the
same copy indices were used. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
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
open Birth
variable {C O N v u o : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "fin" => Finite_d pairs w
local_alias "prod" => M.IsCartesianProduct pairs
variable {a₀ a₁ c₀ c₁ j₀ j₁ t₀ t₁ f₀ f₁ D₀ D₁ d₀ d₁ X₀ X₁ Y₀ Y₁ u₀ u₁ r₀ r₁ : M.Domain}
open Mesh

theoremₛ cross_meet (m : BooleanZF.Meet_d pairs A R a b c)
    (l : BooleanZF.Meet_d pairs A R a x d) (r : BooleanZF.Meet_d pairs A R d b t) :
    BooleanZF.Meet_d pairs A R c x t := by
  refine ⟨r.1,fun v hv => ?_⟩
  rw [r.2 v hv,l.2 v hv,m.2 v hv]
  exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩

theoremₛ meeting_votes (pan : Panel_d pairs A R z J F)
    (ha : M.mem a A) (hx : M.mem x A)
    (l : BooleanZF.Meet_d pairs A R a x a₀) (h : Vote_d M F a₀ j) :
    Vote_d M F a j ∧ Vote_d M F x j := by
  obtain ⟨_,_,_,states⟩ := pan
  obtain ⟨U,ju,u⟩ := h
  obtain ⟨au,xu⟩ := ((states j U ju).2.2.1 _ ha _ hx _ l).mp u
  exact ⟨⟨U,ju,au⟩,⟨U,ju,xu⟩⟩

theoremₛ opposed_votes (pan : Panel_d pairs A R z J F) (hx : M.mem x A)
    (neg : BooleanZF.Imp_d pairs A R x z y) (h : Vote_d M F y j) : ¬ Vote_d M F x j := by
  obtain ⟨_,_,ff,states⟩ := pan
  obtain ⟨U,ju,u⟩ := h
  rintro ⟨V,jv,v⟩
  exact ((states j U ju).2.2.2 _ hx _ neg).mp u ((ff.1.2 _ _ _ jv ju) ▸ v)

section
variable (hw : M.IsOmega w) (alg : BooleanZF.Boolean_d pairs A R z)
    (pr : Charge_d pairs w A R z f) (pan : Panel_d pairs A R z J F)
include hw alg pr

theoremₛ charge_old_accuracy (n c : Mesh Z hw) (hx : M.mem x A) (neg : BooleanZF.Imp_d pairs A R x z y)
    (l : BooleanZF.Meet_d pairs A R a x a₀) (r : BooleanZF.Meet_d pairs A R a y a₁)
    (d : TrialPart_d pairs w A R J F f E n.val c.val a₀ D₀)
    (e : TrialPart_d pairs w A R J F f E n.val c.val a₁ D₁)
    (apart : M.IsDisjoint D₀ D₁) (un : M.IsUnionOfTwo D D₀ D₁)
    (be : M.mem b E) (hb : M.mem b A) (m : BooleanZF.Meet_d pairs A R a b t)
    (v : ∀ j, M.mem j X ↔ M.mem j D ∧ Vote_d M F b j) :
    Accurate_d pairs f n.val (c+c+(1+1)).val t X := by
  obtain ⟨t₀,m₀⟩ := alg.meet _ _ l.1 hb
  obtain ⟨t₁,m₁⟩ := alg.meet _ _ r.1 hb
  obtain ⟨dis,join⟩ := divide_event Z hw alg m.1 hx neg (cross_meet Z m l m₀) (cross_meet Z m r m₁)
  obtainₛ X₀,v₀ := ⟪j ∈ D₀ | vote_sat_l(F,b,j)⟫
  obtainₛ X₁,v₁ := ⟪j ∈ D₁ | vote_sat_l(F,b,j)⟫
  have s₀ : M.MemberSubset X₀ D₀ := fun j h => ((v₀ j).mp h).1
  have s₁ : M.MemberSubset X₁ D₁ := fun j h => ((v₁ j).mp h).1
  have f₀ := ZF.finite_subset_l pairs zf d.2.1 s₀
  have f₁ := ZF.finite_subset_l pairs zf e.2.1 s₁
  have union : M.IsUnionOfTwo X X₀ X₁ := by
    intro j
    rw [v j,un j,v₀ j,v₁ j,or_and_right]
  exact charge_accurate_union Z pr n c m₀.1 m₁.1 dis join f₀ f₁
    (ZF.finite_union_l pairs zf hw f₀ f₁ union)
    (fun j h => apart j ⟨s₀ j h.1,s₁ j h.2⟩) union
    (d.2.2.2.2 b be hb _ _ m₀ v₀) (e.2.2.2.2 b be hb _ _ m₁ v₁)

include pan in
theoremₛ charge_combine_trials (n c : Mesh Z hw)
    (ins : ∀ b, M.mem b H ↔ M.mem b E ∨ b = x)
    (ha : M.mem a A) (hx : M.mem x A) (neg : BooleanZF.Imp_d pairs A R x z y)
    (l : BooleanZF.Meet_d pairs A R a x a₀) (r : BooleanZF.Meet_d pairs A R a y a₁)
    (d : TrialPart_d pairs w A R J F f E n.val c.val a₀ D₀)
    (e : TrialPart_d pairs w A R J F f E n.val c.val a₁ D₁) :
    ∃ D, TrialPart_d pairs w A R J F f H n.val (c+c+(1+1)).val a D := by
  obtainₛ D,un := ⟪D₀ ∪ D₁⟫
  have left j (h : M.mem j D₀) := meeting_votes Z pan ha hx l (d.2.2.1 j h)
  have right j (h : M.mem j D₁) := meeting_votes Z pan ha neg.1 r (e.2.2.1 j h)
  have miss j (h : M.mem j D₁) := opposed_votes Z pan hx neg (right j h).2
  have apart : M.IsDisjoint D₀ D₁ := fun j m => miss j m.2 (left j m.1).2
  have fd := ZF.finite_union_l pairs zf hw d.2.1 e.2.1 un
  obtain ⟨dis,join⟩ := divide_event Z hw alg ha hx neg l r
  refine ⟨D,fun j h => ((un j).mp h).elim (d.1 j) (e.1 j),fd,fun j h =>
    ((un j).mp h).elim (fun h => (left j h).1) (fun h => (right j h).1),
    charge_accurate_union Z pr n c l.1 r.1 dis join d.2.1 e.2.1 fd apart un d.2.2.2.1 e.2.2.2.1,?_⟩
  intro b bh hb t X m v
  rcases (ins b).mp bh with be | rfl
  · exact charge_old_accuracy Z hw alg pr n c hx neg l r d e apart un be hb m v
  have eq := m.unique_l pairs alg.order l
  have ex : X = D₀ := by
    apply Z.1.eq_of_same_members
    intro j
    rw [v j,un j]
    exact ⟨fun h => h.1.resolve_right (fun k => miss j k h.2),fun h => ⟨.inl h,(left j h).2⟩⟩
  rw [eq,ex]
  exact charge_accurate_larger Z pr l.1 n c _ d.2.1 d.2.2.2.1
    (le_trans (le_add_of_nonneg_right c.nonneg) (le_add_of_nonneg_right (Mesh.nonneg _)))
end

variable (hw : M.IsOmega w) (alg : BooleanZF.Boolean_d pairs A R z)
    (pr : Probability_d pairs w A R z f) (pan : Panel_d pairs A R z J F)
include hw alg pr

theoremₛ old_accuracy (n c : Mesh Z hw) (hx : M.mem x A) (neg : BooleanZF.Imp_d pairs A R x z y)
    (l : BooleanZF.Meet_d pairs A R a x a₀) (r : BooleanZF.Meet_d pairs A R a y a₁)
    (d : TrialPart_d pairs w A R J F f E n.val c.val a₀ D₀)
    (e : TrialPart_d pairs w A R J F f E n.val c.val a₁ D₁)
    (apart : M.IsDisjoint D₀ D₁) (un : M.IsUnionOfTwo D D₀ D₁)
    (be : M.mem b E) (hb : M.mem b A) (m : BooleanZF.Meet_d pairs A R a b t)
    (v : ∀ j, M.mem j X ↔ M.mem j D ∧ Vote_d M F b j) :
    Accurate_d pairs f n.val (c+c+(1+1)).val t X :=
  charge_old_accuracy Z hw alg (charge_of_price Z pr) n c hx neg l r d e apart un be hb m v

include pan in
theoremₛ combine_trials (n c : Mesh Z hw)
    (ins : ∀ b, M.mem b H ↔ M.mem b E ∨ b = x)
    (ha : M.mem a A) (hx : M.mem x A) (neg : BooleanZF.Imp_d pairs A R x z y)
    (l : BooleanZF.Meet_d pairs A R a x a₀) (r : BooleanZF.Meet_d pairs A R a y a₁)
    (d : TrialPart_d pairs w A R J F f E n.val c.val a₀ D₀)
    (e : TrialPart_d pairs w A R J F f E n.val c.val a₁ D₁) :
    ∃ D, TrialPart_d pairs w A R J F f H n.val (c+c+(1+1)).val a D :=
  charge_combine_trials Z hw alg (charge_of_price Z pr) pan n c ins ha hx neg l r d e

end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
