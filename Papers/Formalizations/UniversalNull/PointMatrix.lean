import Formalizations.UniversalNull.SequenceMatrix
import Formalizations.UniversalNull.MatrixSeparation
import Formalizations.UniversalNull.PreparationWindow
import Formalizations.UniversalNull.HighMarks

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
variable {M : Structure.{1}} (Z : M.Models ZFC)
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
variable {Ω : M.Domain → Prop}
variable (prep : Prepared pairs w a B R D S) (gen : Generic_d M B R B Ω)
local_alias "target" => extension_l M (ZFC.models_zf_l Z) B R B Ω
local_alias "loc" => extension_l M (ZFC.models_zf_l Z) e V e (fun p => M.mem p e ∧ Ω p)
variable (gb : Ω b) (ι : M.Domain → (target).Domain)
variable (chk : ∀ x t, Check_d M b x t → Qval_d M B R B Ω t (ι x))
variable (full : ∀ x y, (target).mem y (ι x) ↔ ∃ i, M.mem i x ∧ ι i = y)
variable (inj : Function.Injective ι)
local_alias "ez" => preserves_zfc_l prep.sys.order Z gen
open InfinitaryCombinatorics.Forcing.Boolean
open InfinitaryCombinatorics.CountableSupport.Values
variable (sa : Ground.Level_d pairs w a) (sk : Ground.Level_d pairs a k)
    (sc : Ground.Level_d pairs k c) (cc : Ccc_d M pairs k B R B)
    (size : ∀ e, M.mem e D → card e a) (large : card B c)
    (height : fn h D c) (high : ArbitraryHigh_d M w c D R S h)
    (top : ∀ p, M.mem p B → ent p b R)

include prep gen gb chk full inj sa sk sc cc size large height high in
theoremₛ every_window {Q : (target).Domain} (power : (target).IsPowerSetOf Q (ι w)) :
    (target).IsCardinalSuccessor (pairing ez) (ι c) (ι k) ∧
    (target).CardinalLessOrEqual (pairing ez) (ι c) Q := by
  have ik := show M.IsInfiniteCardinal pairs w k from
    ⟨sk.1.1,CantorMass.trans Z prep.inf.2 (inc Z (sk.1.1.1.transitive.memberSubset sk.1.2.1))⟩
  have dom := dominates_high Z prep gen gb ι chk full inj ik sc.1 cc height high
  have win := combined_window Z prep gen gb ι chk full inj sa sk sc cc size large power dom
  obtain_dep ⟨f,bij⟩ := win.2.2.2.2.2.2
  exact ⟨win.2.2.2.2.1,f,bij.1⟩

include prep gen gb chk full inj sa sk sc cc size large height high top in
theoremₛ point_matrix (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    {Q Y : (target).Domain} (power : (target).IsPowerSetOf Q (ι w))
    (sub : (target).MemberSubset Y Q)
    (big : ¬ (target).CardinalLessOrEqual (pairing ez) Y (ι k)) :
    ∃ H, MatrixDown M w c B R H ∧ MatrixApart_d M w c B R H ∧
      ∃ F, (target).IsSetInjectionFromTo (pairing ez) F (ι c) Q ∧
        (∀ i x, Entry_d (target) i x F → (target).mem x Y) ∧ MatrixReads Z (Ω := Ω) ι H c w F := by
  obtain_dep ⟨t,nt,ty⟩ := value_name_l (M := M) (B := B) (R := R) (z := B) (U := Ω) Y
  have hb := (gen.proper b gb).1
  obtain_dep ⟨H,low,read⟩ := sequence_matrix Z prep.sys.order hb nt c k w
  obtain ⟨succ,up⟩ := every_window Z prep gen gb ι chk full inj sa sk sc cc size large height high power
  obtain_dep ⟨F,ff,yes,law⟩ := read Ω gen gb ι chk full Y ty Q power succ up
  refine ⟨H,low,?_,F,ff,yes sub big,law⟩
  apply matrix_apart Z prep.sys.order low enum onto
  intro Γ generic i hi j hj agree
  obtain_dep ⟨p,gp⟩ := generic.inhabited
  have bt := generic.upward p b gp hb (top p (generic.proper _ gp).1)
  obtain_dep ⟨u,check,all,one⟩ := check_map_l prep.sys.order zf generic bt
  have nz := preserves_zfc_l prep.sys.order Z generic
  obtain_dep ⟨A,powA⟩ := ZF.exists_powerSet (ZFC.models_zf_l nz) (u w)
  obtain ⟨succ',up'⟩ := every_window Z prep generic bt u check all one sa sk sc cc size large height high powA
  obtain_dep ⟨X,tx⟩ := name_value_l (R := R) (z := B) (U := Γ) nt
  obtain_dep ⟨g,fg,_,bits⟩ := read Γ generic bt u check all X tx A powA succ' up'
  obtain_dep ⟨x,hx,ix⟩ := fg.1.2.2 (u i) ((all _ _).mpr ⟨i,hi,rfl⟩)
  obtain_dep ⟨y,hy,jy⟩ := fg.1.2.2 (u j) ((all _ _).mpr ⟨j,hj,rfl⟩)
  have eq : x = y := by
    apply nz.1.eq_of_same_members
    intro v
    by_cases hv : v ∈ u w
    · obtain_dep ⟨n,hn,rfl⟩ := (all _ _).mp hv
      exact (bits i hi x ix n hn).trans ((agree n hn).trans (bits j hj y jy n hn).symm)
    exact iff_of_false (fun h => hv ((powA x).mp hx _ h)) (fun h => hv ((powA y).mp hy _ h))
  exact one (fg.2 _ _ y (eq ▸ ix) jy)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
