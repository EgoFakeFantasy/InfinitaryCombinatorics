import RestrictedGeneric
import MixedSections

/-! Factor the localization bound through the identity width. The existing Tukey reduction then works for every divergent width. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail.Preliminary
open Matrix Submatrix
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

variable {A' B' R' V' C' D' P' Q' S' T' F' G' X' Y' N' : M.Domain}
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs
variable {π ℓ ν₀ ν₁ ν₂ ν₃ θ₀ θ₁ θ₂ θ₃ θ₄ θ₅ θ₆ θ₇ : M.Domain}
open Bookkeeping
local_alias "key" => Matrix.Triple_d M
variable {P₀ R₀ T₀ B₀ A₀ Q₀ F₀ V₀ D₀ G₀ S₀ W₀ U₀ J₀ K₀ X₀ Y₀ L₀ H₀ N₀ E₀ : M.Domain}
open DiagramCodes

/-- A function taking finite sets as values is converted into the
binary relation used by the localization system. The row bound is i,
including the empty row at zero. -/
theoremₛ turn (hw : M.IsOmega w)
    (id' : ∀ i, M.mem i w → ent i i k)
    (data : Restricted.Capture_d pairs w S) :
    ∃ r, slots pairs w k r ∧ ∀ i f, ent i f S → WidthCoding.Captures M w f r := by
  obtain_dep ⟨s,⟨P,_,fs,bound⟩,catch'⟩ := data
  obtainₛ r,rel,edge := ⟪i,x ∈ w | ∃ a, entry_sat_l(i,a,s) ∧ x ∈ a⟫ using pairs
  refine ⟨r,⟨rel,?_⟩,?_⟩
  · intro i hi
    obtain_dep ⟨a,_,ia⟩ := fs.2.2 i hi
    refine ⟨i,hi,id' i hi,a,bound i a ia,?_⟩
    intro x _ ix
    obtain_dep ⟨_,_,b,ib,xb⟩ := (edge i x).mp ix
    exact fs.1.2 i b a ib ia ▸ xb
  intro j f jf
  obtain_dep ⟨n,hn,ok⟩ := catch' j f jf
  obtain_dep ⟨m,sm,hm⟩ := hw.1.2 n hn
  refine ⟨m,hm,?_⟩
  intro i hi late x hx ix
  obtain_dep ⟨a,_,ia⟩ := fs.2.2 i hi
  have ni : M.mem n i := by
    rcases (hw.isOrdinal kp).compare_eq_l Z.1 hn hi with eq | lt | gt
    · exact (late (eq ▸ sm.predecessor_mem)).elim
    · exact lt
    exact (late ((sm i).mpr (.inl gt))).elim
  exact (edge i x).mpr ⟨hi,hx,a,ia,ok i hi ni a x ia ix⟩

theoremₛ local_bound (hw : M.IsOmega w) (rect : prod N w w)
    (fh : func h w w) (grow : WidthCoding.Diverges M w h)
    (o : ord ξ)
    (solve : ∀ Y, card Y ξ → (∀ f, M.mem f Y → func f w w) →
      ∃ S, Includes M S Y ∧ Restricted.Capture_d pairs w S) :
    (localSystem pairs w h).dual.Below pairs ξ := by
  obtainₛ k,fk,read := ⟪i ∈ w ↦ j ∈ w | j = i⟫ using pairs
  obtain_dep ⟨X,source⟩ := slot_space Z rect h
  obtain_dep ⟨Y,target⟩ := slot_space Z rect k
  have map : (localSystem pairs w h).Reduces (localSystem pairs w k) pairs :=
    WidthCoding.local_reduction Z hw fh fk grow (fun _ _ => Iff.rfl) source target
      (fun _ r b => ⟨r,b⟩) (fun _ s => s.2)
  apply map.dual.below Z o
  intro U size real
  obtain_dep ⟨S,inc,data⟩ := solve U size real
  obtain_dep ⟨r,small',hit⟩ := turn Z hw (fun i hi => (read i i).mpr ⟨hi,rfl⟩) data
  refine ⟨r,small',?_⟩
  intro f hf bad
  obtain_dep ⟨i,ix⟩ := inc f hf
  exact bad (hit i f ix)

end Guardrail.Preliminary
end InfinitaryCombinatorics.CountableSupport
