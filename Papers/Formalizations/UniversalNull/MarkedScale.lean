import Formalizations.UniversalNull.MarkedPrice
import Formalizations.UniversalNull.MeshReflection

/-! Read uniform open-cover tests from ground truth values, including internally nonstandard scales. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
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
open YesMetaZFC.SetTheory.Internal
variable {μ ν ξ η α β γ δ ρ σ τ E₂ X₂ Y₂ K₀ K₁ K₂ A₁ A₂ : M.Domain}
variable {e e₀ e₁ d₀ d₁ t₀ t₁ s₀ s₁ p₀ p₁ q₀ q₁ r₀ r₁ : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w)
open RandomInput
variable {Φ Ψ Λ Ξ Δ Θ Φ₁ Ψ₁ Λ₁ Δ₁ y₁ B₁ G₁ H₁ N₁ O₁ : M.Domain}
open Forest Insertion Samples.Pricing
variable (ord : Cond_order_d M B R B) (step : Two_step_d M B R B b A T W C S)
    (big : Cond_order_d M C S C) (reg : Forest.Regular_d M C S D V z)
    (alg : BooleanZF.Cba_d pairs D V z)
    (pr : Projection_d pairs C S B R f)
    (coord : ∀ x p, ent x p f ↔ M.mem x C ∧ ∃ s, KPair_d M x p s)
    (base : Forest.Regular_d M B R K H z) (emb : Embedding_d pairs C f K H z D V F E)
    (cols : StageColumns_d M B R f D Φ)
variable {Ω : M.Domain → Prop} (gen : Generic_d M B R B Ω)
local_alias "Ext" => extension_l M zf B R B Ω
local_alias "ez" => preserves_zfc_l ord Z gen
local_alias "tar" => kpair_interpretation_l Ext (And.left ez) (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l ez)))
local_alias "hit" => Prefix.InFiber M Z B R Ω
variable {A' T' P' s' t' u' v' K' H' z' g' X' Y' G' r' Γ : (Ext).Domain}
    (va : Qval_d M B R B Ω A A') (vt : Qval_d M B R B Ω T T') (gb : Ω b)
    (oa : Cond_order_d Ext A' T' A')
variable (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)
variable (vp : Qval_d M B R B Ω t P')
    (ι : M.Domain → (Ext).Domain)
    (chk : ∀ x t, Check_d M b x t → Qval_d M B R B Ω t (ι x))
    (inj : Function.Injective ι)
    (all : ∀ q v, (Ext).mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    {O' C' L' U' V' : (Ext).Domain}
local_alias "mem'" => image_member_l ι inj all
local_alias "rand" => Full_d tar (ι w) P' A' T'
local_alias "ex" => fun u v => Expand_d (Ext) (ι w) P' (ι u) v
variable (nat : (Ext).IsOmega (ι w)) (random : rand)
open BooleanZF
variable {χ : M.Domain} (change : InputChange_d pairs P D V z Φ Ψ g r χ)
open Samples Samples.Mesh Samples.Average Birth
variable (actual : ActualTable_d zf w B R b W t A T D F z V K Q X₀)
local_alias "meetMark" => fun I => ∃ p, Ω p ∧ M.mem p I
local_alias "mv" => move Z ez ι inj all hw nat

include hw ord gen va vt gb stage vp chk inj all nat random actual

theoremₛ marked_zero (hy : M.mem Y D) (j : Mesh Z hw)
    (pt : pow I (j+1).val) (ft : fin I) (hd : M.mem d w)
    (mark : Mark_d M X₀ Y (testScale Z hw ft).val d L) (good : meetMark L)
    (zero : ∀ i, ¬ M.mem i d) :
    ∃ O, Error_d tar (ι w) P' (ι j.val) O ∧ ∀ s, hit Y s → Almost_d tar (ι w) P' s O := by
  obtain_dep ⟨K',H',z',g',y,r',ro,ba,data,ym,read,yr,entry⟩ :=
    marked_price Z ord gen va vt gb stage vp ι chk inj all actual hy (testScale Z hw ft).mem
      hd mark good
  have pt' := RandomCode.finite_power Z ez ι inj all hw nat (j+1).small pt
  have ft' := small_words ez nat ((mem').mpr (j+1).mem) pt'
  have eq : (mv) (j+1) = (mv) j + 1 := by rw [move_add,move_one]
  have pt'' : (Ext).IsPowerSetOf (ι I) ((mv) j + 1).val := by rw [← eq]; exact pt'
  have low : digit (data.1.2.1 _ _ yr).1 (testScale ez nat ft') = 0 := by
    rw [← move_scale Z hw ez ι inj all nat ft ft',moved_digit Z ez ι inj all hw nat _
      (⟨d,hd⟩ : Mesh Z hw) _ entry]
    rw [mesh_zero Z (a := (⟨d,hd⟩ : Mesh Z hw)) zero,move_zero]
  obtain_dep ⟨O,err,cov⟩ := zero_section ez nat random ro ba data ym yr ((mv) j) pt'' ft' low
  exact ⟨O,err,fun s h => cov s ((read s).mpr h)⟩

theoremₛ marked_nonzero (hy : M.mem Y D) (m : Mesh Z hw)
    (hd : M.mem d w) (mark : Mark_d M X₀ Y m.val d L) (good : meetMark L)
    (pos : ∃ i, M.mem i d) (err : Error_d tar (ι w) P' (ι (m+1+1+1+1).val) O')
    (cov : ∀ s, hit Y s → Almost_d tar (ι w) P' s O') : False := by
  obtain_dep ⟨K',H',z',g',y,r',ro,_,data,ym,read,yr,entry⟩ :=
    marked_price Z ord gen va vt gb stage vp ι chk inj all actual hy m.mem hd mark good
  have eq : (mv) (m+1+1+1+1) = (mv) m + 1 + 1 + 1 + 1 := by simp only [move_add,move_one]
  have ev : Error_d tar (ι w) P' ((mv) m + 1 + 1 + 1 + 1).val O' := by rw [← eq]; exact err
  obtain_dep ⟨i,hi⟩ := pos
  exact covered_digit ez nat random ro data ym yr ((mv) m) ev
    (fun s hs => cov s ((read s).mp hs)) entry _ ((mem').mpr hi)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
