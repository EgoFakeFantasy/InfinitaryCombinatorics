import SlalomOptions
import BoundAbsoluteness

/-! Absoluteness of finite slalom options between the ground and a prefix. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace Narrow

variable {ω W D V b p q r s f g h i j x y n k H Y : M.Domain}
open Bounding (Table Mark_d)
variable {u v Y₀ h₀ h₁ u₀ v₀ W₀ A₀ : M.Domain}

open RowQuotient
variable {α β γ B R C S δ F K N X E L A τ a m y₀ : M.Domain} {U : M.Domain → Prop}
local_alias "later" => extension_l M zf B R B U
local_alias "atRow" => Miller.CheckedAt Z Property ω Y₀ b

variable {P : Structure.{u}} (z : P.Models ZFC) (e : M.Domain → P.Domain)
    (inj : Function.Injective e) (all : ∀ a y, P.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)

include Z z inj all

theorem live_iff :
    Live_d P (e ω) (e C) (e D) (e V) (e H) (e p) (e f) ↔ Live_d M ω C D V H p f := by
  have edge := image_entry_iff_l e inj all (KP.exists_pair kp) z.1
  have mem {a b} : P.mem (e a) (e b) ↔ M.mem a b := image_member_l e inj all
  constructor
  · intro live t ht cmp k hk
    obtain_dep ⟨u,hu,up,ut,hit⟩ := live _ (mem.mpr ht)
      ((Bounding.compat_iff Z z e inj all).mpr cmp) _ (mem.mpr hk)
    obtain ⟨r,hr,rfl⟩ := (all D u).mp hu
    exact ⟨r,hr,(edge r p V).mpr up,(edge r t V).mpr ut,(hit_iff Z z e inj all).mp hit⟩
  intro live t ht cmp k hk
  obtain ⟨a,ha,rfl⟩ := (all C t).mp ht
  obtain ⟨l,hl,rfl⟩ := (all ω k).mp hk
  obtain_dep ⟨r,hr,rp,ra,hit⟩ := live a ha ((Bounding.compat_iff Z z e inj all).mp cmp) l hl
  exact ⟨e r,mem.mpr hr,(edge r p V).mp rp,(edge r a V).mp ra,(hit_iff Z z e inj all).mpr hit⟩

theorem option_iff :
    Option_d P (e ω) (e C) (e D) (e V) (e H) (e W) (e q) (e g) (e k) (e r) (e f) ↔
      Option_d M ω C D V H W q g k r f := by
  have mem {a b} : P.mem (e a) (e b) ↔ M.mem a b := image_member_l e inj all
  exact and_congr mem (and_congr mem (and_congr
    (image_entry_iff_l e inj all (KP.exists_pair kp) z.1 _ _ _).symm
    (and_congr (hit_iff Z z e inj all)
      (and_congr (Bounding.agrees_iff Z z e inj all) (live_iff Z z e inj all)))))

end Narrow

end InfinitaryCombinatorics.CountableSupport
