import Formalizations.UniversalNull.ChangeTrace

/-! Transfer an open cover of a section through a table chart with a uniform, ground-model choice of precision. -/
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
variable (chart : PrefixChart_d pairs w P n a U h l A g)
    (img : Prefix.Slice_d pairing (ι w) P' (ι n) (ι a) O' U')
    (push : Pre_d N₀ P' l' U' V')

def CoversImages (ι : M.Domain → N₀.Domain) (w P g : M.Domain) (P' O' V' : N₀.Domain) : Prop :=
  ∀ X X', Clopen_d M w P X → Expand_d N₀ (ι w) P' (ι X) X' → N₀.MemberSubset X' O' →
    ∃ Y Y', Clopen_d M w P Y ∧ Pre_d M P g Y X ∧ Expand_d N₀ (ι w) P' (ι Y) Y' ∧
      N₀.MemberSubset Y' V'

include hw py Z' inj all py' hi hj modulus chart in
theoremₛ change_open (err : Error_d pairing (ι w) P' (ι j) O') :
    ∃ V', Error_d pairing (ι w) P' (ι i) V' ∧ CoversImages ι w P g P' O' V' := by
  have law := checked_law Z Z' ι inj all hw py
  have ch := chart
  obtain_dep ⟨hn,_,adm,_⟩ := ch
  obtain_dep ⟨h',l',both,ext,_⟩ := extend_twin Z' law.1 py' (law.2 P' py').1
    (check_twin Z Z' ι inj all adm.1)
  obtain_dep ⟨U',img⟩ := Prefix.slice_exists Z' (ι w) P' (ι n) (ι a) O'
  have light := append_error Z' law.1 py' ((mem').mpr hn) ((mem').mpr hj) err img
  obtain_dep ⟨V',push⟩ := pre_exists Z' P' l' U'
  refine ⟨V',image_error Z hw py Z' ι inj all py' adm.1 both ext hi hj modulus light push,?_⟩
  intro X X' cx ex xo
  exact change_trace Z hw py Z' ι inj all py' both ext chart img push cx ex xo

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
