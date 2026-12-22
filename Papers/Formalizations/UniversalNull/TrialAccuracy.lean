import Formalizations.UniversalNull.Charge
import Formalizations.UniversalNull.GridSum
import Formalizations.UniversalNull.BooleanSplit
import Formalizations.UniversalNull.SampleCopies

/-! A finite trial relative to an event a. It asks for an absolute count
error for each intersection with a, uniform in the mesh. The trial can
be empty when the event is small at the chosen mesh. -/
namespace YesMetaZFC.SetTheory.Definitional.Project.Formula
derive_free_closed isDisjoint
derive_free_closed isUnionOfTwo
derive_free_closed isCardinalAddition
end YesMetaZFC.SetTheory.Definitional.Project.Formula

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

section
variable (K₀ : kpair_convention_l.Interpretation M)

set_predicate CountGap_d / countGap_m (X k c) in M using K₀ :=
  ⟪∃ i j l, Formula.satisfies_isCardinalOf_iff(i,X) ∧
    Formula.satisfies_isCardinalAddition_iff(j,i,c) ∧
    Formula.satisfies_isCardinalAddition_iff(l,k,c) ∧
    Formula.satisfies_cardinalLessOrEqual_iff(k,j) ∧
    Formula.satisfies_cardinalLessOrEqual_iff(i,l)⟫

set_predicate Accurate_d / charge_accurate_m (f n c a X) in M using K₀ :=
  ⟪∀ r k, entry_sat_l(a,r,f) → entry_sat_l(n,k,r) → CountGap_d(X,k,c)⟫

set_predicate TrialPart_d / trialPart_m (w A R J F f E n c a D) in M using K₀ :=
  ⟪D ⊆ J ∧ finite_sat_l(w,D) ∧ (∀ j ∈ D, vote_sat_l(F,a,j)) ∧ Accurate_d(f,n,c,a,D) ∧
    ∀ x ∈ E, x ∈ A → ∀ y X, BooleanZF.meet_sat_d(A,R,a,x,y) →
      (∀ j, j ∈ X ↔ j ∈ D ∧ vote_sat_l(F,x,j)) → Accurate_d(f,n,c,y,X)⟫

set_predicate FitsTests_d / fitsTests_m (w A R J F f E) in M using K₀ :=
  ⟪∃ c ∈ w, ∀ n ∈ w, ∀ a ∈ A, ∃ D, TrialPart_d(w,A,R,J,F,f,E,n,c,a,D)⟫
end

variable {hw : M.IsOmega w}

theoremₛ count_gap (k c : Mesh Z hw) (fx : fin X) :
    CountGap_d pairs X k.val c.val ↔ Near (size Z hw fx) k c := by
  let a := size Z hw fx
  have hx : M.IsCardinalOf pairs a.val X := size_spec fx
  constructor
  · rintro ⟨i,j,l,hi,hj,hl,kj,il⟩
    have ei := hi.1.eq_of_equinumerous zf pairs hx.1
      (hi.2.trans zf pairs (hx.2.symm zf pairs))
    subst i
    have ej := Structure.IsCardinalAddition.eq zf pairs hj (sum_spec a c)
    have el := Structure.IsCardinalAddition.eq zf pairs hl (sum_spec k c)
    subst j l
    exact ⟨il,kj⟩
  exact fun h => ⟨a.val,(a+c).val,(k+c).val,hx,sum_spec a c,sum_spec k c,h.2,h.1⟩

theoremₛ charge_accurate_iff (pr : Charge_d pairs w A R z f) (ar : ent a r f)
    (n c : Mesh Z hw) (fx : fin X) :
    Accurate_d pairs f n.val c.val a X ↔
      Near (size Z hw fx) (digit (pr.2.1 a r ar).1 n) c := by
  let hr := (pr.2.1 a r ar).1
  rw [← count_gap]
  constructor
  · exact fun h => h _ _ ar (digit_entry hr n)
  rintro h t k at' nk
  obtain ⟨_,_,ff⟩ := pr.1
  have eq := ff.1.2 _ _ _ ar at'
  subst t
  exact (digit_at hr (n := n) nk) ▸ h

theoremₛ charge_accurate_larger (pr : Charge_d pairs w A R z f) (ha : M.mem a A)
    (n c d : Mesh Z hw) (fx : fin X) (h : Accurate_d pairs f n.val c.val a X)
    (cd : c ≤ d) : Accurate_d pairs f n.val d.val a X := by
  obtain ⟨_,_,ff⟩ := pr.1
  obtain ⟨r,_,ar⟩ := ff.2.2 a ha
  exact (charge_accurate_iff Z pr ar n d fx).mpr (((charge_accurate_iff Z pr ar n c fx).mp h).weaken cd)

theoremₛ charge_accurate_union (pr : Charge_d pairs w A R z f) (n c : Mesh Z hw)
    (ha : M.mem a₀ A) (hb : M.mem a₁ A) (dis : BooleanZF.Meet_d pairs A R a₀ a₁ z)
    (join : BooleanZF.Join_d pairs A R a₀ a₁ a)
    (fx : fin X) (fy : fin Y) (fd : fin D) (apart : M.IsDisjoint X Y)
    (un : M.IsUnionOfTwo D X Y) (l : Accurate_d pairs f n.val c.val a₀ X)
    (r : Accurate_d pairs f n.val c.val a₁ Y) :
    Accurate_d pairs f n.val (c+c+(1+1)).val a D := by
  obtain ⟨_,_,ff⟩ := pr.1
  obtain ⟨u,_,au⟩ := ff.2.2 _ ha
  obtain ⟨v,_,bv⟩ := ff.2.2 _ hb
  obtain ⟨t,_,at'⟩ := ff.2.2 _ join.1
  have add := pr.2.2 _ _ _ _ _ _ au bv at' dis join
  have h := ((charge_accurate_iff Z pr au n c fx).mp l).add ((charge_accurate_iff Z pr bv n c fy).mp r)
  apply (charge_accurate_iff Z pr at' n _ fd).mpr
  rw [size_add fx fy apart un fd]
  exact h.trans (sum_error (pr.2.1 _ _ au).1 (pr.2.1 _ _ bv).1 (pr.2.1 _ _ at').1 add n)

theoremₛ accurate_iff (pr : Probability_d pairs w A R z f) (ar : ent a r f)
    (n c : Mesh Z hw) (fx : fin X) :
    Accurate_d pairs f n.val c.val a X ↔
      Near (size Z hw fx) (digit (pr.2.1 a r ar).1 n) c :=
  charge_accurate_iff Z (charge_of_price Z pr) ar n c fx

theoremₛ accurate_larger (pr : Probability_d pairs w A R z f) (ha : M.mem a A)
    (n c d : Mesh Z hw) (fx : fin X) (h : Accurate_d pairs f n.val c.val a X)
    (cd : c ≤ d) : Accurate_d pairs f n.val d.val a X :=
  charge_accurate_larger Z (charge_of_price Z pr) ha n c d fx h cd

theoremₛ accurate_union (pr : Probability_d pairs w A R z f) (n c : Mesh Z hw)
    (ha : M.mem a₀ A) (hb : M.mem a₁ A) (dis : BooleanZF.Meet_d pairs A R a₀ a₁ z)
    (join : BooleanZF.Join_d pairs A R a₀ a₁ a)
    (fx : fin X) (fy : fin Y) (fd : fin D) (apart : M.IsDisjoint X Y)
    (un : M.IsUnionOfTwo D X Y) (l : Accurate_d pairs f n.val c.val a₀ X)
    (r : Accurate_d pairs f n.val c.val a₁ Y) :
    Accurate_d pairs f n.val (c+c+(1+1)).val a D :=
  charge_accurate_union Z (charge_of_price Z pr) n c ha hb dis join fx fy fd apart un l r

end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
