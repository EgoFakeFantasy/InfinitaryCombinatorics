import MadBlockImage

/-! A countable-support code for uniform gaps. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Mad.Blocks
variable {w κ A C L B S D V T X Y R E J F K H G i j k m n a b s x y p q r f e t P W γ δ α : M.Domain}

theoremₛ reflect_live {N : Structure.{u}} (C : N.Models ZFC)
    (e : M.Domain → N.Domain) (inj : Function.Injective e)
    (all : ∀ a y, N.mem y (e a) ↔ ∃ t, M.mem t a ∧ e t = y)
    (live : Live_d (pairing C) (e w) (e A) (e T)) :
    Live_d pairs w A T := by
  have mem {u v} : N.mem (e u) (e v) ↔ M.mem u v := image_member_l e inj all
  rintro L la ⟨k,hk,f,hf⟩ i hi
  obtain_dep ⟨y,hy,⟨z,hz⟩,out⟩ := live _ ((subset_iff e inj all).mpr la)
    ⟨e k,mem.mpr hk,e f,image_injection_l e inj all hf⟩ _ (mem.mpr hi)
  obtain ⟨s,hs,rfl⟩ := (all T y).mp hy
  obtain ⟨m,hm,rfl⟩ := (all s z).mp hz
  refine ⟨s,hs,⟨m,hm⟩,fun r hr => ?_⟩
  obtain ⟨lt,no⟩ := out _ (mem.mpr hr)
  exact ⟨mem.mp lt,fun x hx h => no _ (mem.mpr hx) (mem.mpr h)⟩

/-- Pull back just the family of omitted blocks. All the exceptional
members are covered by the corresponding prefix set. -/
theoremₛ from_code {N : Structure.{u}} (C : N.Models ZFC)
    (e : M.Domain → N.Domain) (inj : Function.Injective e)
    (all : ∀ a y, N.mem y (e a) ↔ ∃ t, M.mem t a ∧ e t = y)
    (hw : M.IsOmega w) (blocks : Space pairs w D) (keep : Protected_d pairs w A)
    {Y : N.Domain} (sub : N.MemberSubset Y (e A))
    (td : N.MemberSubset (e T) (e D)) (live : Live_d (pairing C) (e w) (e A) (e T))
    (miss : ∀ a, N.mem a Y → ∀ s, N.mem s (e T) → ¬ N.MemberSubset s a) :
    N.CardinalLessOrEqual (pairing C) Y (e w) := by
  obtainₛ S,mem := ⟪a ∈ A | ∀ s ∈ T, ¬ (s ⊆ a)⟫
  have bad := of_omitted Z hw blocks ((subset_iff e inj all).mp td)
    (reflect_live Z C e inj all live) (Y := S) (fun a ha => ((mem a).mp ha).2)
  obtain_dep ⟨g,hg⟩ := keep S (fun a ha => ((mem a).mp ha).1) bad
  refine BlockSplitting.small_subset C (X := e S) ?_ ⟨e g,image_injection_l e inj all hg⟩
  intro x hx
  obtain ⟨a,ha,rfl⟩ := (all A x).mp (sub x hx)
  exact (image_member_l e inj all).mpr ((mem a).mpr ⟨ha,fun s hs sa =>
    miss _ hx _ ((image_member_l e inj all).mpr hs) ((subset_iff e inj all).mpr sa)⟩)

end Mad.Blocks

end InfinitaryCombinatorics.CountableSupport
