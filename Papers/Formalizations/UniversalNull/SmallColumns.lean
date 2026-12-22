import Formalizations.UniversalNull.NearlyFull
import Formalizations.UniversalNull.Main

/-! If each horizontal word leaves only a tiny vertical remainder, cover their union at the original vertical cost. -/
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
local_alias "plus" => M.IsOrdinalAddition pairs
variable {x₀ x₁ y₀ y₁ z₀ z₁ : M.Domain}

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate CoverWord_d / coverWord_m (Y a n m f K P w) bound in M using I₀ :=
  ⟪CantorMass.clopen_sat_l(w,P,Y) ∧ CantorMass.tiny_sat_l(w,m,Y) ∧
    ∀ z ∈ K, ∀ x, bitRead_sat_l(w,f,z,x) → CantorMass.agree_sat_l(n,a,x) → z ∈ Y⟫

include hw py

theoremₛ one_small_column (split : BitSplit_d pairs w f g)
    (hn : M.mem n w) (hr : M.mem r w) (sum : plus m n r)
    (kp' : M.MemberSubset K P) (miss : ∀ z, M.mem z K → ¬ M.mem z U)
    (rect : RectBelow_d M w P f g U A X) (inside : Inside_d M P A n a)
    (big : NearlyFull_d pairs w P r X) : ∃ Y, CoverWord_d pairs Y a n m f K P w := by
  obtain_dep ⟨_,E,cut,tiny⟩ := big
  have ce := clopen_diff Z hw (full hw P) rect.2.1 cut
  obtain_dep ⟨T,slice⟩ := Prefix.slice_exists Z w P n a E
  have ct := Prefix.push_clopen Z hw py hn slice ce
  have sm := (Prefix.tiny_slice Z hw py hn hr sum ce.1 slice).mp tiny
  obtain_dep ⟨h,inj,attach⟩ := select_prefix Z hw split hn
  obtain_dep ⟨Y,pre⟩ := bit_pull Z w P h T
  refine ⟨Y,bit_clopen Z hw py inj.1 pre ct,(bit_tiny Z hw py inj
    (ZF.ordinalAddition_mem_omega zf pairs hw hn hr sum) pre ct).mp sm,?_⟩
  intro z hz x ax ag
  obtain_dep ⟨y,ay⟩ := bit_read Z split.2.1.1 z
  have ey := (cut y).mpr ⟨(py y).mpr ay.1,fun hy =>
    miss z hz (rect.2.2 z (kp' z hz) x (inside x ((py x).mpr ax.1) ag) y hy ax ay)⟩
  obtain_dep ⟨t,b⟩ := bit_read Z inj.1 z
  have at' := attach z x y t ax ay b
  exact (pre z).mpr ⟨kp' z hz,t,(slice t).mpr
    ⟨(py t).mpr b.1,y,ey,link ag at'.1,at'.2⟩,b⟩

theoremₛ sum_columns (hn : M.mem n w) (hr : M.mem r w) (sum : plus m n r)
    (dec : Decided_d M P C n)
    (small : ∀ a, M.mem a C → ∃ Y, CoverWord_d pairs Y a n m f K P w) :
    ∃ V, Clopen_d M w P V ∧ Tiny_d pairs w r V ∧
      ∀ z, M.mem z K → ∀ x, BitRead_d M w f z x → M.mem x C → M.mem z V := by
  obtain_dep ⟨A,wa⟩ := words Z n C
  obtainₛ W,pw := ⟪𝒫(n)⟫
  obtainₛ Q,pq := ⟪𝒫(P)⟫
  let ρ := ((((((Definable.nilEnv w).push w).push P).push K).push f).push m).push n
  let φ : BinarySchema 6 := {code := closedₛ[coverWord_m_freeClosed] coverWord_m}
  have read a Y : φ.denote ρ a Y ↔ CoverWord_d pairs Y a n m f K P w :=
    readₛ coverWord_sat_l pairs Z.1 ((ρ.push a).push Y)
  obtain_dep ⟨d,map,choice⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := A) (Y := Q) (by
    intro a ha
    obtain_dep ⟨Y,good⟩ := small a ((wa a).mp ha).1
    exact ⟨Y,(pq _).mpr good.1.1,(read a Y).mpr good⟩)
  obtainₛ I,ran := ⟪ranₛ(d)⟫
  obtainₛ V,un := ⟪⋃I⟫
  have rule a Y (ay : ent a Y d) := (read a Y).mp (choice a Y ay)
  have iw := trans Z (family_size Z map ran) (inc Z fun a h => (pw a).mpr ((wa a).mp h).2)
  have fi : fin I := by
    obtain_dep ⟨s,hs,ws⟩ := small_words Z hw hn pw
    exact ⟨s,hs,trans Z iw ws⟩
  have cl Y (h : M.mem Y I) := ((ran Y).mp h).elim fun a ay => (rule a Y ay).1
  have cost Y (h : M.mem Y I) := ((ran Y).mp h).elim fun a ay => (rule a Y ay).2.1
  refine ⟨V,clopen_finite_union Z hw fi cl un,
    sum_slices Z hw py hn hr sum pw iw cost (fun _ e => (un _).mp e),?_⟩
  intro z hz x b hx
  obtain_dep ⟨a,_,an,_,_,pat⟩ := decompose Z n x
  have ap := (py a).mpr (fun i e => (hw.isOrdinal kp).transitive n hn i (an i e))
  have ac := dec x hx a ap (flip (patch_on pat))
  obtain_dep ⟨Y,_,ay⟩ := map.2.2 a ((wa a).mpr ⟨ac,an⟩)
  exact (un _).mpr ⟨Y,(ran _).mpr ⟨a,ay⟩,(rule a Y ay).2.2 z hz x b (patch_on pat)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
