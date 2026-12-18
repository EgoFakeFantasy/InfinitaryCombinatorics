import TracePreimage

/-! Each positive section belongs to the actual intermediate extension. -/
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

variable {U₀ : M.Domain → Prop}
local_alias "later" => extension_l M zf D V D U₀
local_alias "prior" => extension_l M zf B R B (fun p => M.mem p B ∧ U₀ p)

variable (ez : (later).Models ZFC) (e : M.Domain → (later).Domain)
  (chk : ∀ a s, Check_d M b a s → Qval_d M D V D U₀ s (e a))
  (inj : Function.Injective e) {G' : (later).Domain}
  (filter : ∀ y, y ∈ G' ↔ ∃ p, U₀ p ∧ e p = y)
include ez chk inj filter

/-- The positive section for every index is an actual element of
the earlier extension. No smallness restriction on the section or
on the set of old codes is involved. -/
theorem section_in_prefix (st : Row_stage_d M α B R b)
    {j'} (h : PrefixMap Z B R D V U₀ j') (w C T i : M.Domain) :
    ∃ L, ∀ x, Seen_d (later) (e w) (e C) G' (e T) (e B) (e i) x ↔ x ∈ j' L := by
  obtain_dep ⟨p,hp⟩ := h.generic.inhabited
  have O := st.order
  have base := st.base
  have top := h.generic.upward p b hp base (st.top p (h.generic.proper p hp).1)
  obtain_dep ⟨f,check,all,fi⟩ := check_map_l O zf h.generic top
  have comm x : j' (f x) = e x := by
    obtain_dep ⟨s,cs,_⟩ := zf_check_l M zf base x
    exact qval_unique_l (h.names _ _ (check x s cs)) (chk x s cs)
  obtain_dep ⟨t,name⟩ := gname_exists_l zf base
  obtain_dep ⟨G,val⟩ := name_value_l (R := R) (z := B) (U := fun q => M.mem q B ∧ U₀ q) name.1
  have cut := gname_value_l zf O h.generic name val f check
  have agree q (hq : q ∈ f B) : j' q ∈ G' ↔ q ∈ G := by
    obtain ⟨r,hr,rfl⟩ := (all B q).mp hq
    rw [comm,cut,filter]
    constructor
    · rintro ⟨s,hs,eq⟩
      exact ⟨r,⟨hr,inj eq ▸ hs⟩,rfl⟩
    rintro ⟨s,hs,eq⟩
    exact ⟨s,hs.2,congrArg e (fi eq)⟩
  have section' := seen_image h.zfc ez j' h.injective h.full agree (f w) (f C) (f T) (f i)
  simp only [comm] at section'
  exact section'

end RowTrace
end InfinitaryCombinatorics.CountableSupport
