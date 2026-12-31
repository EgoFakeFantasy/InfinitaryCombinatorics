import MatrixContinuum
import MatrixDensity

/-! Exact computation of the continuum in the extension by an infinite Cohen matrix. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Matrix
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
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

variable {B' R' C' J' D' V' E' I' F' G' H' K' S' U' X' Y' : M.Domain}
local_alias "fin" => Finite_d pairs
local_alias "prod" => M.IsCartesianProduct pairs
variable (box : Box pairs w b δ γ W X L F' G' D V P Q A T t)
include box
variable (gen : Generic_d M D V D Ω)
    (e : M.Domain → (large).Domain)
    (chk : ∀ a t, Check_d M b a t → Qval_d M D V D Ω t (e a))
    (full : ∀ a y, y ∈ e a ↔ ∃ z, M.mem z a ∧ e z = y)
    (inj : Function.Injective e)
include gen chk full inj
variable (C₀ : (large).Models ZFC)
include C₀
local_alias "op" => kpair_interpretation_l (large) (And.left C₀)
  (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l C₀)))

/-- The general continuum upper bound only needs a density
estimate for the ground iterand. -/
theoremₛ upper (gb : Ω b) (nat : (large).IsOmega (e w))
    (inf : M.IsInfiniteCardinal pairs w γ) (size : card P γ)
    (space : M.IsFunctionSpace pairs S w γ)
    {Y : (large).Domain} (power : (large).IsPowerSetOf Y (e w)) :
    (large).CardinalLessOrEqual (op) Y (e S) := by
  obtain_dep ⟨H,_,bound,dense⟩ := density Z box inf size
    (ZF.exists_inclusionInjection zf pairs (fun _ h => h)) box.hd box.hv
  have row := Box.row Z box
  have proper := ccc_proper_l row.order Z box.omega (Box.ccc Z box)
  obtainₛ U,py := ⟪𝒫(w)⟫
  exact proper_continuum_of_codes Z box.omega py
    (fun _ _ => sequence_codes Z box.omega inf space py bound) dense row.order proper
      gen gb C₀ e chk full inj nat power

omit box gen chk in
theoremₛ equinumerous (h : M.Equinumerous pairs X Y) :
    (large).Equinumerous (op) (e X) (e Y) := by
  obtain_dep ⟨f,fn,onto⟩ := h
  refine ⟨e f,image_injection_l e inj full fn,?_⟩
  intro y hy
  obtain ⟨a,ha,rfl⟩ := (full Y y).mp hy
  obtain_dep ⟨b,hb,ba⟩ := onto a ha
  exact ⟨e b,(image_member_l e inj full).mpr hb,
    (image_entry_iff_l e inj full (KP.exists_pair kp) C₀.1 b a f).mp ba⟩

/-- The new continuum is the *old* γ^ω. In particular we do not
identify this with γ at singular cardinals of countable cofinality. -/
theoremₛ continuum (gb : Ω b) (nat : (large).IsOmega (e w))
    (inf : M.IsInfiniteCardinal pairs w γ) (size : card P γ)
    (space : M.IsFunctionSpace pairs S w γ) (count : M.IsCardinalOf pairs α S)
    (wits : Witness_d (op) (e w) (e γ)) {Y : (large).Domain}
    (power : (large).IsPowerSetOf Y (e w)) :
    (large).IsCardinalOf (op) (e α) Y := by
  have row := Box.row Z box
  have cc := Box.ccc Z box
  have cγ := ccc_infinite_cardinal_l row.order Z gen box.omega cc inf gb e inj full chk
  have len := length_bound C₀ nat cγ.1 wits power
  have sub x (hx : x ∈ e S) : (large).IsSetFunctionFromTo (op) x (e w) (e γ) := by
    obtain ⟨f,hf,rfl⟩ := (full S x).mp hx
    exact image_function_l e inj full ((space f).mp hf)
  have lo := sequences_below C₀ nat power len sub
  have hi := upper Z box gen e chk full inj C₀ gb nat inf size space power
  have eq := ZF.equinumerous_of_cardinalLessOrEqual (ZFC.models_zf_l C₀) (op) lo hi
  obtain_dep ⟨s,hs⟩ := inf.2
  obtain_dep ⟨f,hf⟩ := base_le_sequences Z box.omega space
  obtain_dep ⟨g,hg⟩ := count.2.symm zf pairs
  obtain_dep ⟨u,hu⟩ := ZF.exists_compositionInjection zf pairs hs hf
  have big : M.IsInfiniteCardinal pairs w α := ⟨count.1,ZF.exists_compositionInjection zf pairs hu hg.1⟩
  have ca := ccc_infinite_cardinal_l row.order Z gen box.omega cc big gb e inj full chk
  exact ⟨ca.1,(equinumerous Z e full inj C₀ count.2).trans (ZFC.models_zf_l C₀) (op) eq⟩

end Matrix
end InfinitaryCombinatorics.CountableSupport
