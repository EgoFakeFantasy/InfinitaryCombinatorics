import TraceApproximation
import SplitLimit

/-! Continuity of the prefix reals at stages tall in the final model. -/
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

/-- Uncountable cofinality in the last model implies boundedness
of every ground countable support. Work only downwards here. -/
theorem tall_pull {N : Structure.{u}} (z : N.Models ZFC) (e : M.Domain → N.Domain)
    (inj : Function.Injective e) (full : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (ord : M.IsOrdinal α) (tall : Tall_d (pairing z) (e w) (e α)) :
    BoundedLimit Z w α := by
  have mem {x y} : N.mem (e x) (e y) ↔ M.mem x y := image_member_l e inj full
  refine ⟨⟨ord,?_,?_⟩,?_⟩
  · obtain_dep ⟨x,hx⟩ := tall.1.2.1
    obtain ⟨y,hy,_⟩ := (full α x).mp hx
    exact ⟨y,hy⟩
  · intro x hx
    obtain_dep ⟨v,hv,xv⟩ := tall.1.2.2 _ (mem.mpr hx)
    obtain ⟨y,hy,rfl⟩ := (full α v).mp hv
    exact ⟨y,hy,mem.mp xv⟩
  rintro S sub ⟨f,hf⟩
  obtain_dep ⟨v,hv,cut⟩ := Tall_d.bound z tall (e S) ((subset_iff e inj full).mpr sub)
    ⟨e f,image_injection_l e inj full hf⟩
  obtain ⟨a,ha,rfl⟩ := (full α v).mp hv
  exact ⟨ord,sub,a,ha,fun x hx => Or.inr (mem.mp (cut _ (mem.mpr hx)))⟩

variable {U₀ : M.Domain → Prop}
local_alias "later" => extension_l M zf D V D U₀
local_alias "prior" => extension_l M zf B R B (fun p => M.mem p B ∧ U₀ p)

/-- The layer at a tall stage is exhausted by its strict predecessors.
The code in the final model and the real in the intermediate model are
related by the same prefix name. -/
theorem continuous (hw : M.IsOmega ω)
    (sys : Row_system_d pairs δ F K b) (supp : Row_system_supp_d pairs true ω F)
    (pr : Proper_d pairs ω B R B) (lim : BoundedLimit Z ω α)
    (hb : Entry_d M α B F) (hr : Entry_d M α R K)
    {j'} (h : PrefixMap Z B R D V U₀ j') (ord : M.IsOrdinal γ) (ha : M.mem α γ)
    (e : M.Domain → (later).Domain)
    (chk : ∀ a s, Check_d M b a s → Qval_d M D V D U₀ s (e a))
    (full : ∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y)
    {C' G'} (table : StageCodes Z γ F K ω e C' G')
    {Y' : (prior).Domain} (sub : (later).MemberSubset (j' Y') (e ω)) :
    ∃ a, a ∈ e α ∧ AtStage_d (later) (e ω) (e F) C' G' (j' Y') a := by
  obtain_dep ⟨f,check,comm⟩ := prefix_checks Z h sys hb hr e chk
  have small := (subset_iff j' h.injective h.full (Y := Y') (w := f ω)).mp
    (by rw [comm]; exact sub)
  obtain_dep ⟨β,L,S,r,hβ,hl,hs,nr,val⟩ :=
    early_names Z hw sys supp pr lim hb hr h.generic f check Y' small
  exact ⟨e β,(full α _).mpr ⟨β,hβ,rfl⟩,
    (table β L S (ord.transitive α ha β hβ) hl hs _ sub).mpr ⟨r,nr,h.names Y' r val⟩⟩

end RowTrace
end InfinitaryCombinatorics.CountableSupport
