import Formalizations.UniversalNull.TraceDeck
import Formalizations.UniversalNull.DiagonalOldClopen
import Formalizations.UniversalNull.RandomForcedTrace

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

include Z' inj all hw py in
theoremₛ cheap_iff (sub : M.MemberSubset X P)
    (tr : ∀ x, M.mem x P → (N₀.mem (ι x) X' ↔ M.mem x X)) :
    Cheap_d tar (ι w) (ι i) X' ↔ Cheap_d pairs w i X := by
  have nat := (checked_law Z Z' ι inj all hw py).1
  constructor
  · rintro ⟨l,hl,s,h⟩
    obtain_dep ⟨n,hn,rfl⟩ := (all w l).mp hl
    exact ⟨n,hn,(image_successor_iff_l kp Z'.1 ι inj all).mpr s,
      (check_tiny Z Z' ι inj all hw nat py sub tr hn).mp h⟩
  rintro ⟨l,hl,s,h⟩
  exact ⟨ι l,(mem).mpr hl,(image_successor_iff_l kp Z'.1 ι inj all).mp s,
    (check_tiny Z Z' ι inj all hw nat py sub tr hl).mpr h⟩

include Z Z' inj all hw py in
theoremₛ cheap_trace (bk : Book_d M w P T) (py' : N₀.IsPowerSetOf P' (ι w))
    {i : N₀.Domain} (hi : N₀.mem i (ι w)) (cl : Clopen_d N₀ (ι w) P' X')
    (cost : Cheap_d tar (ι w) i X') :
    ∃ b, N₀.mem b (ι T) ∧ Cheap_d tar (ι w) i b ∧
      ∀ y, N₀.mem y b ↔ N₀.mem y (ι P) ∧ N₀.mem y X' := by
  obtain_dep ⟨j,hj,rfl⟩ := (all w i).mp hi
  have nat := (checked_law Z Z' ι inj all hw py).1
  obtain_dep ⟨b,hb,tr⟩ := old_clopen Z Z' ι inj all hw nat py py' cl
  have pay := (cheap_iff Z hw py Z' ι inj all hb.1 tr).mp cost
  refine ⟨ι b,(mem).mpr ((bk b).mpr hb),
    (cheap_iff Z hw py Z' ι inj all hb.1 (fun _ _ => mem)).mpr pay,?_⟩
  intro y
  constructor
  · intro hy
    obtain_dep ⟨x,hx,rfl⟩ := (all b y).mp hy
    exact ⟨(mem).mpr (hb.1 x hx),(tr x (hb.1 x hx)).mpr hx⟩
  rintro ⟨hy,xy⟩
  obtain_dep ⟨x,hx,rfl⟩ := (all P y).mp hy
  exact (mem).mpr ((tr x hx).mp xy)

include Z Z' inj all hw py in
theoremₛ cheap_expand (bk : Book_d M w P T) (py' : N₀.IsPowerSetOf P' (ι w))
    (hb : M.mem b T) (cost : Cheap_d pairs w i b)
    (ex : Expand_d N₀ (ι w) P' (ι b) X') :
    Clopen_d N₀ (ι w) P' X' ∧ Cheap_d tar (ι w) (ι i) X' := by
  have law := checked_law Z Z' ι inj all hw py
  have cl := (bk b).mp hb
  obtain_dep ⟨c,tr⟩ := expand_clopen Z' law.1 ((law.2 P' py').1) (check_clopen ι inj all cl) ex
  exact ⟨c,(cheap_iff Z hw py Z' ι inj all cl.1
    (fun x hx => (tr _ ((mem).mpr hx)).trans mem)).mpr cost⟩

include all in
theoremₛ image_key (key : LayerKey_d M v α i n b) :
    LayerKey_d N₀ (ι v) (ι α) (ι i) (ι n) (ι b) := by
  obtain_dep ⟨s,t,hs,ht,hv⟩ := key
  exact ⟨ι s,ι t,image_kpair_l ι all hs,image_kpair_l ι all ht,image_kpair_l ι all hv⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
