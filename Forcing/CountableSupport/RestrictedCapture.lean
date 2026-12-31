import RestrictedDemands
import PrefixContinuum

/-! One internal slalom with the original width bound captures every promise in the stock, even when read in a further extension. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail.Restricted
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
open FilterZF
local_alias "mark" => Bounding.Mark_d M
local_alias "key" => Matrix.Triple_d M
local_alias "word" => Stem.Sequence pairs
open Stem Localization
variable {φ χ₀ : BinarySchema 1}
variable {N₀ : Structure.{u}} (C₀ : N₀.Models ZFC) (j₀ : M.Domain → N₀.Domain)
  (inj : Function.Injective j₀)
  (full : ∀ a y, N₀.mem y (j₀ a) ↔ ∃ x, M.mem x a ∧ j₀ x = y)
  (hw : M.IsOmega w) (part : Slice_d M R D T B V)
  {H₀ : N₀.Domain} (sub : N₀.MemberSubset H₀ (j₀ B))
  (gen : Generic_d M B V B (fun p => N₀.mem (j₀ p) H₀))
  (live : ∃ f, M.mem f R ∧ func f w w)

include inj full hw part sub gen live
local_alias "U₀" => fun p => N₀.mem (j₀ p) H₀


theoremₛ captures (pos : Stem.Order_d locStemTest catchTest pairs w D T t) :
    ∃ s, Stem.Slalom_d (pairing C₀) (j₀ w) s (j₀ w) ∧
      ∀ f, M.mem f R → func f w w →
      ∃ n, N₀.mem n (j₀ w) ∧ ∀ i, N₀.mem i (j₀ w) → N₀.mem n i →
        ∀ a x, Entry_d N₀ i a s → Entry_d N₀ i x (j₀ f) → N₀.mem x a := by
  have info {p s F} (hp : N₀.mem (j₀ p) H₀) (ps : KPair_d M p s F) :=
    (loc_read Z w s F).mp (admissible Z gen part pos hp ps)
  have single {i a c} (x : Cell M U₀ i a) (y : Cell M U₀ i c) : a = c := by
    refine common_cell_of_directed Z pos (fun _ _ => directed gen part) ?_ x y
    intro p s F hp ps
    obtain_dep ⟨⟨_,_,⟨_,_,fn,_⟩,_⟩,_⟩ := info hp ps
    exact fn.1
  obtain_dep ⟨g,sl,read⟩ := slalom_of_cells Z C₀ j₀ inj full sub single
    (fun hp ps => info hp ps) (by
      intro i hi
      obtain_dep ⟨f,hf,ff⟩ := live
      obtain_dep ⟨p,hp,s,F,a,ps,_,ia⟩ := slot_hit Z gen part hw pos hi hf ff
      exact ⟨a,p,s,F,hp,ps,ia⟩)
  refine ⟨g,sl,?_⟩
  intro f hf ff
  obtain_dep ⟨o,_,ho⟩ := hw.1.1
  obtain_dep ⟨p,hp,s,F,_,ps,pay,_⟩ := slot_hit Z gen part hw pos ho hf ff
  obtain_dep ⟨⟨n,hn,⟨_,_,fn,_⟩,_⟩,_⟩ := info hp ps
  have mem {x y} : N₀.mem (j₀ x) (j₀ y) ↔ M.mem x y := image_member_l j₀ inj full
  refine ⟨j₀ n,mem.mpr hn,?_⟩
  intro i hi ni y x gy fx
  obtain_dep ⟨k,a,c,rfl,rfl⟩ := slot_pull Z C₀ j₀ inj full sub ((read i y).mp gy).2
  obtain_dep ⟨l,u,fu,eq,rfl⟩ := image_entry_pull_l kp C₀.1 j₀ inj full fx
  have e := inj eq
  subst l
  obtain_dep ⟨v,va,ok⟩ := promised_of_directed Z hw pos (fun _ _ => directed gen part)
    hp ps pay fn (mem.mp hi) (mem.mp ni) c
  exact mem.mpr ((catch_read Z w v f).mp ok k (mem.mp hi) a u va fu)

end Guardrail.Restricted
end InfinitaryCombinatorics.CountableSupport
