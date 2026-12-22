import Formalizations.UniversalNull.ReversePrice

/-! A nonzero digit at one precision bounds the other factor at every
precision if the product vanishes. This works for internal naturals. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P Q f g h x y u v a b i j m n r s t X Y A B V T : M.Domain}
variable {R D k l p q c d A₀ N O C E F G H I J K L S U W z o : M.Domain}
variable {X₀ X₁ Y₀ Y₁ E₀ E₁ W₀ W₁ V₀ V₁ T₀ T₁ u₀ u₁ a₀ a₁ b₀ b₁ c₀ c₁ n₀ n₁ : M.Domain}
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "fn" => M.IsSetFunctionFromTo pairs
open InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open Mesh Birth
open Samples.Disintegration
open YesMetaZFC.SetTheory.Internal
open Forest Insertion Samples.Pricing
variable (ord : Cond_order_d M B R B) (step : Two_step_d M B R B b A T W C S)
    (big : Cond_order_d M C S C) (reg : Forest.Regular_d M C S D V z)
    (alg : BooleanZF.Cba_d pairs D V z)
    (pr : Projection_d pairs C S B R f)
    (coord : ∀ x p, ent x p f ↔ M.mem x C ∧ ∃ s, KPair_d M x p s)
    (base : Forest.Regular_d M B R K H z) (emb : Embedding_d pairs C f K H z D V F E)
variable (hw : M.IsOmega w) (py : pow P w) (names : FactorNames_d M B R A T t)
    (book : ClosedBook_d M w P L)
    (rand : Full_d pairs w P N O) (old : Forest.Regular_d M N O I J z)
    (ck : Check_d M b w k) (cl : Check_d M b L l)
variable (tab : CoreTable_d pairs w P N I B R b k t l C G)
    (ff : fn h I D)
    (map : ∀ a Y, ent a Y h ↔ M.mem a I ∧ EventClosure_d M C S G a Y)
variable (ground : BooleanZF.Cba_d pairs I J z) (data : CellPrice_d pairs w P N I J z g)
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (top : ∀ p, M.mem p B → ent p b R) (src : BooleanZF.Cba_d pairs K H z)
    {σ τ : M.Domain}

include hw in
theoremₛ product_vanishes (hr : UnitReal_d pairs w r) (pos : NonzeroValue_d M r)
    (pu : Probability_d pairs w D V z u) (ys : ent y s u) (zt : ent z v u)
    (law : ProductValue_d pairs w r s v) : y = z := by
  obtain ⟨n,k,nk,has⟩ := pos
  let a : Mesh Z hw := ⟨n,hr.1.input_mem_of_pairMember nk⟩
  have ha : 0 < digit hr a := (pos_iff _).mpr (by rw [digit_at hr (n := a) nk]; exact has)
  have hs := (pu.2.1 _ _ ys).1
  have ht := (pu.2.1 _ _ zt).1
  obtain ⟨c,bound⟩ := (product_iff (Z := Z) hr hs ht hw).mp law
  apply charge_zero Z hw pu ys ((c+1)*a)
  intro p
  rcases p.nonneg.eq_or_lt with e|hp
  · exact le_trans (digit_le hs p) (le_trans e.ge (Mesh.nonneg _))
  have emp : digit ht p = 0 := mesh_zero Z ((pu.2.1 _ _ zt).2.1 rfl _ _ (digit_entry ht p))
  have est := (bound p).1
  rw [emp,zero_mul,zero_add] at est
  have lower : p ≤ (digit hr p + 1)*a := by
    refine le_trans ?_ (coherent hr a p)
    exact le_trans (one_mul p).symm.le (mul_le_mul_of_nonneg_right (Mesh.one_le ha) p.nonneg)
  apply le_of_mul_le_mul_right _ hp
  calc
    digit hs p * p ≤ digit hs p * ((digit hr p+1)*a) :=
      mul_le_mul_of_nonneg_left lower (Mesh.nonneg _)
    _ = (digit hr p * digit hs p + digit hs p)*a := by
      rw [← mul_assoc,mul_add,mul_one,mul_comm (digit hs p)]
    _ ≤ (c*p + p)*a := mul_le_mul_of_nonneg_right (add_le_add est (digit_le hs p)) a.nonneg
    _ = (c+1)*a*p := by rw [mul_right_comm (c+1),add_mul c,one_mul]

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate PositiveRect_d / positiveRect_m (D V z F h) in M using I₀ :=
  ⟪∀ a x Y y, entry_sat_l(a,x,h) → entry_sat_l(Y,y,F) →
    ¬ Formula.satisfies_extensionalEq_iff_eq(a,z) → ¬ Formula.satisfies_extensionalEq_iff_eq(Y,z) →
    ¬ BooleanZF.meet_sat_d(D,V,x,y,z)⟫

include hw emb data alg ff in
theoremₛ positive_rect (pu : Probability_d pairs w D V z u)
    (law : RectangleLaw_d pairs w D V F h g u) : PositiveRect_d pairs D V z F h := by
  intro a x Y y ax yy nz ne m
  obtain ⟨_,_,pg⟩ := data.1.1
  obtain ⟨_,_,fu⟩ := pu.1
  obtain ⟨r,_,ar⟩ := pg.2.2 _ (ff.input_mem_of_pairMember ax)
  obtain ⟨s,_,ys⟩ := fu.2.2 _ (emb.1.function.output_mem_of_pairMember yy)
  obtain ⟨t,_,zt⟩ := fu.2.2 _ alg.bot_mem
  have zero := product_vanishes Z hw (data.1.2.1 _ _ ar).1 ((data.1.2.1 _ _ ar).2.2.2 nz)
    pu ys zt (law _ _ _ _ _ _ _ _ ax ar yy m ys zt)
  exact ne (emb.2.2.1 _ _ _ yy (by rw [zero]; exact emb.1.zero))

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
