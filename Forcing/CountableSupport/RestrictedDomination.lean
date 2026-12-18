import RestrictedDemands

/-! Read one dominating function for the designated stock in any further extension containing the filter. -/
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
open FilterZF Stem.Limit
local_alias "mark" => Bounding.Mark_d M
local_alias "key" => Matrix.Triple_d M
local_alias "word" => Stem.Sequence pairs
open CantorMass Stem Localization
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

theoremₛ dominates (pos : Stem.Order_d natStemTest domTest pairs w D T t) :
    ∃ g, N₀.IsSetFunctionFromTo (pairing C₀) g (j₀ w) (j₀ w) ∧
      ∀ f, M.mem f R → func f w w → Values.Eventually_d N₀ (j₀ w) (j₀ f) g := by
  have info {p s F} (hp : N₀.mem (j₀ p) H₀) (ps : KPair_d M p s F) :=
    (nat_read Z w s F).mp (admissible Z gen part pos hp ps)
  have single {i a c} (x : Cell M U₀ i a) (y : Cell M U₀ i c) : a = c := by
    refine common_cell_of_directed Z pos (fun _ _ => directed gen part) ?_ x y
    intro p s F hp ps
    obtain_dep ⟨⟨_,_,fn⟩,_⟩ := info hp ps
    exact fn.1
  have inside {i a} (c : Cell M U₀ i a) : M.mem a w := by
    obtain_dep ⟨p,s,F,hp,ps,ia⟩ := c
    obtain_dep ⟨⟨_,_,fn⟩,_⟩ := info hp ps
    exact fn.output_mem_of_pairMember ia
  obtain_dep ⟨g,fg,read⟩ := slot_graph_of_cells Z C₀ j₀ inj full sub single inside (by
    intro i hi
    obtain_dep ⟨f,hf,ff⟩ := live
    obtain_dep ⟨p,hp,s,F,a,ps,_,ia⟩ := natural_hit Z gen part hw pos hi hf ff
    exact ⟨a,p,s,F,hp,ps,ia⟩)
  refine ⟨g,fg,?_⟩
  intro f hf ff
  obtain_dep ⟨o,_,ho⟩ := hw.1.1
  obtain_dep ⟨p,hp,s,F,_,ps,pay,_⟩ := natural_hit Z gen part hw pos ho hf ff
  obtain_dep ⟨⟨n,hn,fn⟩,_⟩ := info hp ps
  have mem {x y} : N₀.mem (j₀ x) (j₀ y) ↔ M.mem x y := image_member_l j₀ inj full
  refine ⟨j₀ n,mem.mpr hn,?_⟩
  intro i hi ni x y fx gy
  obtain_dep ⟨k,a,c,rfl,rfl⟩ := slot_pull Z C₀ j₀ inj full sub ((read i y).mp gy).2
  obtain_dep ⟨l,u,fu,eq,rfl⟩ := image_entry_pull_l kp C₀.1 j₀ inj full fx
  have e := inj eq
  subst l
  obtain_dep ⟨v,va,ok⟩ := promised_of_directed Z hw pos (fun _ _ => directed gen part)
    hp ps pay fn (mem.mp hi) (mem.mp ni) c
  have le := (dom_read Z w v f).mp ok k (mem.mp hi) a u va fu
  have ow := hw.isOrdinal kp
  rcases KP.ordinal_trichotomy_l kp (ow.mem (ff.output_mem_of_pairMember fu))
      (ow.mem (inside c)) with e | lt | gt
  · exact Or.inl (congrArg j₀ e)
  · exact Or.inr (mem.mpr lt)
  exact (KP.mem_irrefl_d kp a (le a gt)).elim

end Guardrail.Restricted
end InfinitaryCombinatorics.CountableSupport
