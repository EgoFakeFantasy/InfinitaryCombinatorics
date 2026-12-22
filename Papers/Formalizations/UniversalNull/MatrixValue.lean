import Formalizations.UniversalNull.MatrixTarget
import Formalizations.UniversalNull.TestTransport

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
variable {N₀ : Structure.{u}} (Z' : N₀.Models ZFC) (ι : M.Domain → N₀.Domain)
  (inj : Function.Injective ι) (all : ∀ q v, N₀.mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v)
variable {P' X' : N₀.Domain}
local_alias "mem" => image_member_l ι inj all
local_alias "tar" => pairing Z'

variable {Ω : M.Domain → Prop} {G' : N₀.Domain}
variable (gs : ∀ y, N₀.mem y G' ↔ ∃ p, Ω p ∧ ι p = y)

include Z Z' inj all in
theoremₛ checked_bit : RowBit_d N₀ (ι H) (ι i) (ι n) (ι p) ↔ RowBit_d M H i n p := by
  obtain_dep ⟨x,kx⟩ := (pairs).total i n
  have edge := image_entry_iff_l ι inj all (KP.exists_pair kp) Z'.1
  constructor
  · rintro ⟨y,ky,yp⟩
    have eq : y = ι x := kpair_unique_l _ Z'.1 ky (image_kpair_l ι all kx)
    exact ⟨x,kx,(edge _ _ _).mpr (eq ▸ yp)⟩
  rintro ⟨r,kr,rp⟩
  exact ⟨ι r,image_kpair_l ι all kr,(edge _ _ _).mp rp⟩

include Z Z' inj all gs in
theoremₛ checked_point :
    PointRead_d N₀ (ι w) (ι H) G' (ι i) X' ↔ N₀.MemberSubset X' (ι w) ∧
      ∀ n, M.mem n w → (N₀.mem (ι n) X' ↔ ∃ p, Ω p ∧ RowBit_d M H i n p) := by
  have read n : (∃ y, N₀.mem y G' ∧ RowBit_d N₀ (ι H) (ι i) (ι n) y) ↔
      ∃ p, Ω p ∧ RowBit_d M H i n p := by
    constructor
    · rintro ⟨y,gy,h⟩
      obtain_dep ⟨q,gq,rfl⟩ := (gs _).mp gy
      exact ⟨q,gq,(checked_bit Z Z' ι inj all).mp h⟩
    rintro ⟨q,gq,h⟩
    exact ⟨ι q,(gs _).mpr ⟨q,gq,rfl⟩,(checked_bit Z Z' ι inj all).mpr h⟩
  constructor
  · intro pt
    exact ⟨fun n h => ((pt n).mp h).1,fun n hn => (pt _).trans
      ((and_iff_right ((mem).mpr hn)).trans (read n))⟩
  rintro ⟨sub,bits⟩ y
  by_cases hy : N₀.mem y (ι w)
  · obtain_dep ⟨n,hn,rfl⟩ := (all w _).mp hy
    exact (bits n hn).trans ((read n).symm.trans (and_iff_right hy).symm)
  exact iff_of_false (fun h => hy (sub _ h)) (fun h => hy h.1)

include Z Z' inj all gs hw py in
theoremₛ matrix_sample (bk : Book_d M w P T) (hi : M.mem i w) (hr : M.mem r w)
    (sr : M.SuccessorOf r i) (power : N₀.IsPowerSetOf P' (ι w))
    (sc : N₀.IsCardinalSuccessor tar (ι c) (ι k)) {F' : N₀.Domain}
    (ff : N₀.IsSetInjectionFromTo tar F' (ι c) P')
    (inside : ∀ i x, Entry_d N₀ i x F' → N₀.mem x X')
    (read : ∀ a, M.mem a c → ∀ x, Entry_d N₀ (ι a) x F' → ∀ n, M.mem n w →
      (N₀.mem (ι n) x ↔ ∃ p, Ω p ∧ RowBit_d M H a n p))
    (hit : FoundSampler_d tar G' (ι H) (ι c) (ι T) (ι i) (ι w)) :
    ∃ Y f, N₀.MemberSubset Y X' ∧ N₀.CardinalLessOrEqual tar Y (ι k) ∧
      N₀.IsSetFunctionFromTo tar f P' P' ∧ Uniform_d N₀ (ι w) f ∧ Separates_d N₀ (ι w) f ∧
      ∃ j, N₀.mem j (ι w) ∧ ∀ O, Open_d N₀ (ι w) P' O → Light_d tar (ι w) P' j O →
        ∃ y, N₀.mem y P' ∧ ¬N₀.mem y O ∧ ∃ x, N₀.mem x Y ∧ Entry_d N₀ y x f := by
  obtain_dep ⟨δ,dc,f,⟨A,pa,funF⟩,uni,sep,success⟩ := hit
  have eq := Z'.1.eq_of_same_members A P' fun x => (pa x).trans (power x).symm
  subst A
  have law a x (ax : Entry_d N₀ a x F') : PointRead_d N₀ (ι w) (ι H) G' a x := by
    obtain_dep ⟨l,hl,rfl⟩ := (all c a).mp (ff.1.input_mem_of_pairMember ax)
    exact (checked_point Z Z' ι inj all gs).mpr
      ⟨(power _).mp (ff.1.output_mem_of_pairMember ax),read l hl _ ax⟩
  obtain_dep ⟨Y,sub,size,accept⟩ := sampled_points Z' sc dc ff inside law
  refine ⟨Y,f,sub,size,funF,uni,sep,ι r,(mem).mpr hr,?_⟩
  intro O op light
  obtain_dep ⟨U,code,cover⟩ := encode_new_test Z hw py Z' ι inj all bk power hi hr sr op light
  obtain_dep ⟨y,out,x,hx,yx⟩ := accept f U (success U code)
  exact ⟨y,funF.input_mem_of_pairMember yx,fun h => out (cover _ h),x,hx,yx⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
