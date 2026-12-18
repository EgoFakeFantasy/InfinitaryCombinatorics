import ConeBaire

/-! Cover new small index families by small ground sets via the upstream chain-condition theorem. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Cones
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ κ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
local_alias "order" => Cond_order_d M
local_alias "cmp" => Cmp_d M
variable {Ω : M.Domain → Prop}
local_alias "cut" => fun a => M.mem a B ∧ Ω a
local_alias "small" => extension_l M zf B R B (fun a => M.mem a B ∧ Ω a)
local_alias "large" => extension_l M zf D V D Ω

/-- Work below an arbitrary ordinal bound. The size used for
the square can be an initial ordinal even for noncardinal μ. -/
theoremₛ common (k : ord κ) (inf : M.IsInfiniteCardinal pairs w ν)
    (v : M.mem ν κ) (m : M.mem μ κ) :
    ∃ θ, M.mem θ κ ∧ M.IsInfiniteCardinal pairs w θ ∧ card ν θ ∧ card μ θ := by
  obtain_dep ⟨α,⟨ca,eq⟩,_⟩ := ZF.ordinalCardinal_existsUnique zf pairs (k.mem m)
  have lt : M.mem α κ := by
    rcases KP.ordinal_trichotomy_l kp ca.1 (k.mem m) with e | h | h
    · exact e.symm ▸ m
    · exact k.transitive μ m α h
    exact (ca.2 μ h (eq.symm zf pairs)).elim
  obtain_dep ⟨f,ff⟩ := eq.symm zf pairs
  have refl (x : M.Domain) : card x x := ZF.exists_inclusionInjection zf pairs fun _ h => h
  rcases KP.ordinal_trichotomy_l kp ca.1 inf.1.1 with e | h | h
  · subst α
    exact ⟨ν,v,inf,refl ν,f,ff.1⟩
  · obtain_dep ⟨g,hg⟩ := ZF.exists_inclusionInjection zf pairs (inf.1.1.transitive.memberSubset h)
    exact ⟨ν,v,inf,refl ν,ZF.exists_compositionInjection zf pairs ff.1 hg⟩
  obtain_dep ⟨g,hg⟩ := ZF.exists_inclusionInjection zf pairs (ca.1.transitive.memberSubset h)
  obtain_dep ⟨l,hl⟩ := inf.2
  exact ⟨α,lt,⟨ca,ZF.exists_compositionInjection zf pairs hl hg⟩,⟨g,hg⟩,f,ff.1⟩

variable {z₀ : M.Domain}
variable (O : order D V z₀) (gen : Generic_d M D V z₀ Ω)
local_alias "ext" => extension_l M zf D V z₀ Ω
variable (e : M.Domain → (ext).Domain)
    (inj : Function.Injective e)
    (full : ∀ a y, y ∈ e a ↔ ∃ z, M.mem z a ∧ e z = y)
    (chk : ∀ a t, Check_d M b a t → Qval_d M D V z₀ Ω t (e a))
include O gen chk full inj
variable (C₀ : (ext).Models ZFC)
include C₀
local_alias "op" => kpair_interpretation_l (ext) (And.left C₀)
  (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l C₀)))

/-- A uniform antichain bound below κ suffices. No regularity of
κ is needed, and the family may be new in the extension. -/
theoremₛ cover (gb : Ω b) (hw : M.IsOmega w) (k : ord κ)
    (inf : M.IsInfiniteCardinal pairs w ν) (v : M.mem ν κ)
    (chain : Ccc_d M pairs ν D V z₀) (m : M.mem μ κ)
    {T : (ext).Domain} (sub : (ext).MemberSubset T (e X))
    (size : (ext).CardinalLessOrEqual (op) T (e μ)) :
    ∃ θ Y, M.mem θ κ ∧ M.MemberSubset Y X ∧ card Y θ ∧ (ext).MemberSubset T (e Y) := by
  obtain_dep ⟨θ,lt,big,le,sm⟩ := common Z k inf v m
  obtainₛ W,prod := ⟪θ × θ⟫ using pairs
  obtain_dep ⟨Y,into,⟨f,hf⟩,hit⟩ :=
    ccc_set_cover_l O Z gen chain gb le sm prod e inj full chk sub size
  have id' : card θ θ := ZF.exists_inclusionInjection zf pairs fun _ h => h
  obtain_dep ⟨g,hg⟩ := ZF.infinite_product_l pairs zf hw big id' id' prod
  exact ⟨θ,Y,lt,into,ZF.exists_compositionInjection zf pairs hf hg,hit⟩

theoremₛ directed (gb : Ω b) (hw : M.IsOmega w) (k : ord κ)
    (inf : M.IsInfiniteCardinal pairs w ν) (v : M.mem ν κ)
    (chain : Ccc_d M pairs ν D V z₀) (dir : Directed_d pairs X R κ) :
    Directed_d (op) (e X) (e R) (e κ) := by
  intro a ha T sub size
  obtain ⟨μ,m,rfl⟩ := (full κ a).mp ha
  obtain_dep ⟨θ,Y,lt,into,sm,hit⟩ := cover Z O gen e inj full chk C₀ gb hw k inf v chain m sub size
  obtain_dep ⟨j,hj,law⟩ := dir θ lt Y into sm
  refine ⟨e j,(image_member_l e inj full).mpr hj,fun t ht => ?_⟩
  obtain ⟨i,hi,rfl⟩ := (full Y t).mp (hit t ht)
  exact (image_entry_iff_l e inj full (KP.exists_pair kp) C₀.1 i j R).mp (law i hi)

theoremₛ index_lift (gb : Ω b) (hw : M.IsOmega w) (k : ord κ)
    (inf : M.IsInfiniteCardinal pairs w ν) (v : M.mem ν κ)
    (chain : Ccc_d M pairs ν D V z₀) (index : Index_d pairs X R κ θ) :
    Index_d (op) (e X) (e R) (e κ) (e θ) := by
  obtain_dep ⟨dir,A,⟨f,hf⟩,sub,hit⟩ := index
  refine ⟨directed Z O gen e inj full chk C₀ gb hw k inf v chain dir,
    e A,⟨e f,image_injection_l e inj full hf⟩,?_,?_⟩
  · intro i hi
    obtain ⟨x,hx,rfl⟩ := (full A i).mp hi
    exact (image_member_l e inj full).mpr (sub x hx)
  intro i hi
  obtain ⟨x,hx,rfl⟩ := (full X i).mp hi
  obtain_dep ⟨y,hy,xy⟩ := hit x hx
  exact ⟨e y,(image_member_l e inj full).mpr hy,
    (image_entry_iff_l e inj full (KP.exists_pair kp) C₀.1 x y R).mp xy⟩

end Cones
end InfinitaryCombinatorics.CountableSupport
