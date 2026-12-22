import Formalizations.UniversalNull.PrefixChart
import Formalizations.UniversalNull.CheckedPrefix
import Formalizations.UniversalNull.DiagonalTree
import Formalizations.UniversalNull.PrefixNull

/-! An old forward-image modulus works at the very same precision on new open sets. A prefix attachment only decreases the cost. -/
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
open Forest Insertion RandomInput Prefix Support
variable {Ω : M.Domain}
variable (small : fin Ω) (cart : prod X w P) (fam : Family_d pairs w P X F)
    (left : CellRow_d pairs w P Ω Q) (right : CellRow_d pairs w P Ω O)
variable {N₀ : Structure.{u}} (Z' : N₀.Models ZFC) (ι : M.Domain → N₀.Domain)
    (inj : Function.Injective ι) (all : ∀ q v, N₀.mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v)
local_alias "pairing" => kpair_interpretation_l N₀ (And.left Z') (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z')))
local_alias "edge" => image_entry_iff_l ι inj all (KP.exists_pair kp) (And.left Z')
local_alias "mem'" => image_member_l ι inj all
variable {P' h' l' O' U' V' Y' X' : N₀.Domain}
    (py' : N₀.IsPowerSetOf P' (ι w))
    (tw : Twin_d pairs w P h l) (both : Twin_d pairing (ι w) P' h' l')
    (ext : Extends_d N₀ (ι w) P' (ι h) h')
    (hi : M.mem i w) (hj : M.mem j w)
    (modulus : ∀ X Y, Clopen_d M w P X → Pre_d M P l X Y →
       Tiny_d pairs w j X → Tiny_d pairs w i Y)
variable (hn : M.mem n w)

include hw py hn in
theoremₛ append_error (hk : M.mem k w) (err : Error_d pairs w P k X)
    (img : Prefix.Slice_d pairs w P n a X Y) : Error_d pairs w P k Y := by
  obtain_dep ⟨d,add,_⟩ := ZF.ordinalAddition_existsUnique zf pairs n ((hw.isOrdinal kp).mem hk)
  have law := Prefix.push_light Z hw py hn hk add err.1.1 img err.2
  exact ⟨Prefix.push_open Z hw py hn img err.1,
    fun C cc sub => soften Z (law C cc sub) (Prefix.add_ge Z hw hn hk add) (fun _ h => h)⟩

include hw py Z' inj all py' tw both ext hi hj modulus in
theoremₛ image_error (err : Error_d pairing (ι w) P' (ι j) X')
    (im : Pre_d N₀ P' l' X' Y') : Error_d pairing (ι w) P' (ι i) Y' := by
  have law := checked_law Z Z' ι inj all hw py
  have dense := (law.2 P' py').1
  have old := check_twin Z Z' ι inj all tw
  refine ⟨pre_open Z' both.2.1 both.2.2.2.2 err.1 im,?_⟩
  intro C' cc sub
  obtain_dep ⟨W',pre⟩ := pre_exists Z' P' h' C'
  have cw := pre_clopen Z' both.1 both.2.2.2.1 cc pre
  have small : Tiny_d pairing (ι w) (ι j) W' := by
    apply err.2 _ cw
    intro x hx
    obtain_dep ⟨_,y,hy,xy⟩ := (pre _).mp hx
    exact (read_pre Z' both.2.1 im ((both.2.2.1 _ _).mp xy)).mp (sub _ hy)
  obtain_dep ⟨C,cl,trace⟩ := old_clopen Z Z' ι inj all hw law.1 py py' cc
  obtain_dep ⟨W,pull⟩ := pre_exists Z P h C
  have op := pre_clopen Z tw.1 tw.2.2.2.1 cl pull
  have test : ∀ x, M.mem x P → (N₀.mem (ι x) W' ↔ M.mem x W) := by
    intro x hx
    obtain_dep ⟨y,hy,xy⟩ := tw.1.2.2 x hx
    have xy' := extends_entry Z' dense old.1 ext ((edge _ _ _).mp xy)
    exact (read_pre Z' both.1 pre xy').trans ((trace _ hy).trans (read_pre Z tw.1 pull xy).symm)
  exact (check_tiny Z Z' ι inj all hw law.1 py cl.1 trace hi).mpr
    (modulus _ _ op (twin_pre Z tw cl.1 pull)
      ((check_tiny Z Z' ι inj all hw law.1 py op.1 test hj).mp small))

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
