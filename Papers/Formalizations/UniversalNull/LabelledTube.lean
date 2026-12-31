import Formalizations.UniversalNull.LabelledImage
import Formalizations.UniversalNull.SampleSupport
import Formalizations.UniversalNull.RandomClopens
import Formalizations.UniversalNull.LabelOverlap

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
open Forest RandomInput Insertion
variable {Φ Ψ Λ Φ' Ψ' Λ' Z₀ Z₁ : M.Domain}
variable (alg : BooleanZF.Cba_d pairs D V z) (big : BooleanZF.Boolean_d pairs A S o)
    (hom : BooleanZF.Cbh_d pairs D V z A S o F)
    (mono : ∀ x y t, ent x t F → ent y t F → x = y)
    (reg : Reg_map_d M C K C D V z H) (fh : fn H C D)
variable (tag : TaggedTop_d pairs u R A S o Λ)
    (fw : fn W C u)
    (rule : ∀ p l, ent p l W ↔ ∃ X Y, ent p X H ∧ ent X Y F ∧ ent l Y Λ)
    (nz : ∀ a, M.mem a u → a ≠ B)
variable (pr : ∀ p X, ent p X H → Rpr_d C K C p X) (ro : Regular_d M C K D V z)
    (hk : M.mem k w) (eval : Evaluates_d M w P d O p E C D L N)

include hw py ro hk eval in
theoremₛ tube_event (hm : M.mem m w) (hx : M.mem x C) (tube : OnTube_d pairs w P k m a d O p E L x) :
    ∃ U Y, Prefix.KeyTube_d pairs w P k m a U ∧ ent U Y N ∧ M.mem Y D ∧ M.mem x Y := by
  obtain_dep ⟨r,t,U,l,xt,cl,rect,key⟩ := tube
  obtain_dep ⟨Y,event⟩ := event_exists Z d O E L l ro
  exact ⟨U,Y,key,(eval.2 _ _).mpr ⟨Prefix.cell_clopen Z hw py hk hm key,l,cl,event⟩,
    event.1,event.2.1 _ hx r t xt rect⟩

include alg big hom tag rule pr ro in
theoremₛ labelled_below (xy : ent x y W) (xe : M.mem x X) (hx : M.mem X D)
    (xt : ent X t F) (ly : ent l y R) (lu : ent l U Λ) : ent U t S := by
  obtain_dep ⟨Y,T,xY,yT,yt⟩ := (rule _ _).mp xy
  have sub := (pr x Y xY).2.2 X ((ro.1 _).mp hx) xe
  have le := (ro.2.2 Y X).mpr ⟨hom.function.input_mem_of_pairMember yT,hx,sub⟩
  exact big.order.trans U T t (tag.1.1.output_mem_of_pairMember lu)
    (hom.function.output_mem_of_pairMember yT) (hom.function.output_mem_of_pairMember xt)
    ((tag.2.2.2 _ _ _ _ lu yt).mp ly) (hom.toBh_d.mono_l pairs alg.toBoolean_d big yT xt le)

include hw py alg big hom tag rule pr ro hk eval in
theoremₛ labelled_overlap
    (support : SampleSupport_d pairs w P μ s R e J k A S o Φ Ψ Λ')
    (copy : M.IsSetBijectionFromTo pairs I s t)
    (old : ∀ l U, ent l U Λ → ∀ r, M.mem r e → ent l r R → ∃ X, ent r X Φ ∧ ent U X S)
    (petal : ∀ l U, ent l U Λ → ∀ q q', ent q q' I → ent l q' R → ∃ Y, ent q Y Ψ ∧ ent U Y S)
    (input : ∀ Y Z₀ Z₁, ent Y Z₀ N → ent Z₀ Z₁ F → ent Y Z₁ Λ') :
    LabelOverlap_d pairs w P μ s I R u e J k d O p E L C W := by
  intro m hm a ha r hr x hx y xy tube q q' qq l hl lr lq ly
  obtain_dep ⟨U,_,lu⟩ := tag.1.1.2.2 _ hl
  obtain_dep ⟨X,rx,ux⟩ := old _ _ lu _ hr lr
  obtain_dep ⟨Y,qy,uy⟩ := petal _ _ lu _ _ qq lq
  obtain_dep ⟨Z₀,E',key,img,hd,xe⟩ := tube_event Z hw py ro hk eval hm hx tube
  obtain_dep ⟨Z₁,_,et⟩ := hom.function.2.2 _ hd
  exact support _ hm _ ha _ hr _ (copy.1.1.input_mem_of_pairMember qq) _ key _ _ _ rx qy
    (input _ _ _ img et) _ (tag.1.1.output_mem_of_pairMember lu) (tag.2.1 _ _ lu) ux uy
    (labelled_below Z alg big hom tag rule pr ro xy xe hd et ly lu)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
