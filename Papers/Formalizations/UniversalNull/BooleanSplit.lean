import Formalizations.UniversalNull.SumLimit

/-! Realizing one decision and splitting a test event in the old algebra.
Only finite Boolean operations are needed. -/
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

section
variable (K₀ : kpair_convention_l.Interpretation M)
set_predicate FiniteBoolean_d / finiteBoolean_m (A R z) in M using K₀ :=
  ⟪algebra_sat_l(A,R,z) ∧
    (∀ a ∈ A, ∀ b ∈ A, ∃ c, BooleanZF.imp_sat_l(A,R,a,b,c)) ∧
    ∀ a ∈ A, ∀ b c, BooleanZF.imp_sat_l(A,R,a,z,b) → BooleanZF.imp_sat_l(A,R,b,z,c) →
      Formula.satisfies_extensionalEq_iff_eq(c,a)⟫
end

theoremₛ boolean_iff : FiniteBoolean_d pairs A R z ↔ BooleanZF.Boolean_d pairs A R z := by
  constructor
  · rintro ⟨a,b,c⟩
    exact ⟨order Z a,a.2.2.2.1,a.2.2.2.2.1,fun x y hx hy => a.2.2.2.2.2.1 x hx y hy,
      fun x y hx hy => b x hx y hy,fun x u v hx => c x hx u v⟩
  intro a
  exact ⟨⟨a.order.refl,fun x hx y hy v hv => a.order.trans x y v hx hy hv,
    fun x hx y hy => a.order.antisymm x y hx hy,a.bot_mem,a.bot_le,
    fun x hx y hy => a.meet x y hx hy,fun x hx => a.imp x z hx a.bot_mem⟩,
    fun x hx y hy => a.imp x y hx hy,fun x hx u v => a.double_neg x u v hx⟩

theoremₛ state_through (hw : M.IsOmega w) (alg : Algebra_d pairs A R z)
    (ha : M.mem a A) (pos : a ≠ z) : ∃ U, State_d pairs A R z U ∧ M.mem a U := by
  obtainₛ H,one := ⟪{a}⟫
  have sub x (h : M.mem x H) : x = a := (one x).mp h
  have ah := (one a).mpr rfl
  have b : Base_d M A R z H :=
    ⟨fun x h => (sub x h).symm ▸ ha,fun h => pos (sub z h).symm,⟨a,ah⟩,fun x hx y hy =>
      ⟨a,ah,(sub x hx).symm ▸ alg.1 a ha,(sub y hy).symm ▸ alg.1 a ha⟩⟩
  obtain ⟨U,base,hu,m⟩ := maximal Z hw b
  exact ⟨U,state_of_maximal Z alg base m,hu a ah⟩

variable (hw : M.IsOmega w) (alg : BooleanZF.Boolean_d pairs A R z)
include hw alg

theoremₛ states_test (ha : M.mem a A) (hb : M.mem b A)
    (test : ∀ U, State_d pairs A R z U → M.mem a U → M.mem b U) : ent a b R := by
  obtain ⟨n,neg⟩ := alg.imp b z hb alg.bot_mem
  obtain ⟨m,meet⟩ := alg.meet a n ha neg.1
  apply (alg.neg_test_l pairs ha hb neg meet).mpr
  apply Classical.byContradiction
  intro nz
  obtain ⟨U,st,mu⟩ := state_through Z hw ((boolean_iff Z).mpr alg).1 meet.1 nz
  obtain ⟨au,nu⟩ := (st.2.2.1 a ha n neg.1 m meet).mp mu
  exact (st.2.2.2 b hb n neg).mp nu (test U st au)

/-- The two traces on a test form a disjoint join, witnessed by that test. -/
theoremₛ divide_event (ha : M.mem a A) (hx : M.mem x A)
    (neg : BooleanZF.Imp_d pairs A R x z y)
    (l : BooleanZF.Meet_d pairs A R a x a₀) (r : BooleanZF.Meet_d pairs A R a y a₁) :
    BooleanZF.Meet_d pairs A R a₀ a₁ z ∧ BooleanZF.Join_d pairs A R a₀ a₁ a := by
  have ord := alg.order
  obtain ⟨la,lx⟩ := BooleanZF.meet_bounds_d pairs ord l
  obtain ⟨ra,ry⟩ := BooleanZF.meet_bounds_d pairs ord r
  constructor
  · refine ⟨alg.bot_mem,fun d hd => ⟨fun dz => ?_,fun dd => ?_⟩⟩
    · exact ⟨ord.trans _ _ _ hd alg.bot_mem l.1 dz (alg.bot_le _ l.1),
        ord.trans _ _ _ hd alg.bot_mem r.1 dz (alg.bot_le _ r.1)⟩
    have e := alg.disjoint_l pairs hx hd neg (ord.trans _ _ _ hd l.1 hx dd.1 lx)
      (ord.trans _ _ _ hd r.1 neg.1 dd.2 ry)
    rw [e]; exact ord.refl _ alg.bot_mem
  refine ⟨ha,fun d hd => ⟨fun ad => ⟨ord.trans _ _ _ l.1 ha hd la ad,
    ord.trans _ _ _ r.1 ha hd ra ad⟩,?_⟩⟩
  rintro ⟨ld,rd⟩
  apply states_test Z hw alg ha hd
  intro U st au
  by_cases xu : M.mem x U
  · exact st.2.1 _ ((st.2.2.1 _ ha _ hx _ l).mpr ⟨au,xu⟩) _ hd ld
  exact st.2.1 _ ((st.2.2.1 _ ha _ neg.1 _ r).mpr
    ⟨au,(st.2.2.2 _ hx _ neg).mpr xu⟩) _ hd rd

end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
