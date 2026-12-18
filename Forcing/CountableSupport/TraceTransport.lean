import TraceTags
import SplitTransport

/-! Transport of local codes along full embeddings of membership structures. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace RowTrace

variable {ω w κ γ b δ α β F K D V L B R C G P A i j x y Y X H T q a p c k r E S n W J U I : M.Domain}

variable {N : Structure.{u}} (C₀ : N.Models ZFC) (e : M.Domain → N.Domain)
  (inj : Function.Injective e) (full : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
include Z C₀ inj full

theorem local_image :
    LocalTable_d N (e w) (e B) (e H) ↔ LocalTable_d M w B H := by
  constructor
  · intro loc z hz
    obtain_dep ⟨v,hv,q,hq,key⟩ := loc (e z) ((image_member_l e inj full).mpr hz)
    obtain ⟨n,hn,rfl⟩ := (full w v).mp hv
    obtain ⟨p,hp,rfl⟩ := (full B q).mp hq
    obtain_dep ⟨u,pair⟩ := (pairs).total n p
    have eq := inj (kpair_unique_l N C₀.1 key (image_kpair_l e full pair))
    exact ⟨n,hn,p,hp,eq.symm ▸ pair⟩
  intro loc v hv
  obtain ⟨z,hz,rfl⟩ := (full H v).mp hv
  obtain_dep ⟨n,hn,p,hp,key⟩ := loc z hz
  exact ⟨e n,(image_member_l e inj full).mpr hn,e p,
    (image_member_l e inj full).mpr hp,image_kpair_l e full key⟩

theorem tag_image :
    Tag_d N (e T) (e i) (e H) (e p) ↔ Tag_d M T i H p := by
  have edge := image_entry_iff_l e inj full (KP.exists_pair kp) C₀.1
  constructor
  · rintro ⟨z,key,hit⟩
    obtain_dep ⟨u,pair⟩ := (pairs).total i H
    have eq := kpair_unique_l N C₀.1 key (image_kpair_l e full pair)
    exact ⟨u,pair,(edge u p T).mpr (eq ▸ hit)⟩
  rintro ⟨u,pair,hit⟩
  exact ⟨e u,image_kpair_l e full pair,(edge u p T).mp hit⟩

/-- Reading a local table only requires agreement of the filters
on its own row. No elementarity of the prefix map is used. -/
theorem decode_image {G' : N.Domain}
    (agree : ∀ p, M.mem p B → (N.mem (e p) G' ↔ M.mem p G))
    (loc : LocalTable_d M w B H) :
    Decode_d N (e w) G' (e H) (e X) ↔ Decode_d M w G H X := by
  have edge := image_entry_iff_l e inj full (KP.exists_pair kp) C₀.1
  have law n : (∃ p, N.mem p G' ∧ Entry_d N (e n) p (e H)) ↔
      ∃ q, M.mem q G ∧ Entry_d M n q H := by
    constructor
    · rintro ⟨p,hp,hit⟩
      have pb := local_edge ((local_image Z C₀ e inj full).mpr loc) hit
      obtain ⟨q,hq,rfl⟩ := (full B p).mp pb
      exact ⟨q,(agree q hq).mp hp,(edge n q H).mpr hit⟩
    rintro ⟨q,hq,hit⟩
    exact ⟨e q,(agree q (local_edge loc hit)).mpr hq,(edge n q H).mp hit⟩
  constructor
  · rintro ⟨sub,read⟩
    exact ⟨(subset_iff e inj full).mp sub,fun n hn =>
      (image_member_l e inj full).symm.trans
        ((read _ ((image_member_l e inj full).mpr hn)).trans (law n))⟩
  rintro ⟨sub,read⟩
  refine ⟨(subset_iff e inj full).mpr sub,?_⟩
  intro v hv
  obtain ⟨n,hn,rfl⟩ := (full w v).mp hv
  exact (image_member_l e inj full).trans ((read n hn).trans (law n).symm)

end RowTrace
end InfinitaryCombinatorics.CountableSupport
