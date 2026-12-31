import Formalizations.UniversalNull.LaneCompose
import Formalizations.UniversalNull.PrefixSampledForest
import YesMetaZFC.Tactic.Witness.Maps
import Formalizations.UniversalNull.DiagonalName

/-! Choose the constant top so every actual reindexing fixes the check
anchor, even when the label order is not antisymmetric. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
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

variable {A B C E F G H I J K L S U W Y v u z : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs

open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
variable {N O e o : M.Domain}


open InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput

open InfinitaryCombinatorics.Formalizations.UniversalNull.Insertion
open InfinitaryCombinatorics.Formalizations.UniversalNull.Support
variable {f₁ f₂ f₃ g₁ g₂ g₃ H₁ H₂ H₃ h₁ h₂ h₃ u₁ u₂ u₃ : M.Domain}
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega w) (py : pow P w) (sys : System_d pairs w P X K L a B R)
    (grid : Bits_d M w I J o e) (fin : Finite_d pairs w I)
    (ord : Cond_order_d M B R B) (top : ∀ p, M.mem p B → ent p b R)
    (names : FactorNames_d M B R A T t) (pool : Name_pool_d M B A t W)
    (step : Two_step_d M B R B b A T W C S)
    (big : Cond_order_d M C S C) (reg : Forest.Regular_d M C S D V z)

variable (M : Structure.{u}) in
set_predicate Reorders_d / reorders_m (w P B R f g) in M :=
  ⟪aut_sat_l(B,R,B,g) ∧ (∀ p q, entry_sat_l(p,q,g) ↔
    p ∈ B ∧ q ∈ B ∧ reindexed_sat_l(w,P,f,p,q))⟫

variable (K₀ : kpair_convention_l.Interpretation M) in
set_predicate Combined_d / combined_m (w P X I J o e B R b A T C D V f h) in M using K₀ :=
  ⟪∃ N ∈ w, ∃ g F d H, pieces_sat_l(w,P,X,N,f) ∧ reorders_sat_l(w,P,B,R,f,g) ∧
    entry_sat_l(b,b,g) ∧ operates_sat_l(w,P,I,J,o,e,N,f,F) ∧
    check_sat_l(b,F,d) ∧ namedSpatial_sat_l(B,R,A,T,d,H) ∧ RandomInput.diagonal_sat_l(B,R,C,g,H,D,V,h)⟫

include hw sys in
theoremₛ invariant_top (ha : M.mem a K) (greatest : ∀ x, M.mem x K → ent x a L) :
    ∃ b, M.mem b B ∧ (∀ p, M.mem p B → ent p b R) ∧
      ∀ f g, Reorders_d M w P B R f g → ent b b g := by
  obtain_dep ⟨b,hb,high,all⟩ := Forest.constant_top Z sys hw ha greatest
  have fb := ((sys.2.1 b).mp hb).1
  refine ⟨b,hb,high,?_⟩
  intro f g order
  refine (order.2 b b).mpr ⟨hb,hb,?_⟩
  intro k hk x hx l hl y hy _ d
  exact ⟨fun h => (Forest.unique Z fb (all k hk x hx) h) ▸ all l hl y hy,
    fun h => (Forest.unique Z fb (all l hl y hy) h) ▸ all k hk x hx⟩

include sys in
theoremₛ reorders_comp (fp : Pieces_d pairs w P X N f₁)
    (comp : ∀ k x l y, Point_d M f₃ k x l y ↔ ∃ i t, Point_d M f₁ k x i t ∧ Point_d M f₂ i t l y)
    (first : Reorders_d M w P B R f₁ g₁) (second : Reorders_d M w P B R f₂ g₂)
    (third : Reorders_d M w P B R f₃ g₃) :
    ∀ p r, ent p r g₃ ↔ ∃ q, ent p q g₂ ∧ ent q r g₁ := by
  have forward p q r (pq : ent p q g₂) (qr : ent q r g₁) : ent p r g₃ := by
    obtain ⟨hp,_,pq'⟩ := (second.2 p q).mp pq
    obtain ⟨_,hr,qr'⟩ := (first.2 q r).mp qr
    refine (third.2 p r).mpr ⟨hp,hr,?_⟩
    intro k hk x hx l hl y hy xy d
    obtain_dep ⟨i,t,xt,ty⟩ := (comp k x l y).mp xy
    obtain ⟨_,_,hi,ht⟩ := point_domain Z sys.1 fp xt
    exact (qr' k hk x hx i hi t ht xt d).trans (pq' i hi t ht l hl y hy ty d)
  intro p r
  refine ⟨?_,fun ⟨q,pq,qr⟩ => forward p q r pq qr⟩
  intro pr
  obtain_dep ⟨q,pq⟩ := second.1.total p (third.1.domain p r pr).1
  obtain_dep ⟨u,qu⟩ := first.1.total q (second.1.domain p q pq).2
  exact ⟨q,pq,third.1.functional p u r (forward p q u pq qu) pr ▸ qu⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
