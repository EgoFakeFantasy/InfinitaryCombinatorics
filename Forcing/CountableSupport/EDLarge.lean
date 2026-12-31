import EDAmalgam
import EDPromiseStep

/-! Intersect the large sets for new digits times side positions inside the model. In particular the index set is not required to be externally finite. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail.Eventual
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
variable (M : Structure.{u}) in
set_predicate Safe_d / safe_m (D f t E) in M :=
  ⟪∀ a i n y, kpair_sat_l(t,a,i) → kpair_sat_l(a,n,y) →
    ∀ k ∈ E, ∀ p j g, entry_sat_l(k,p,f) → Position_d(p,i,j) →
      entry_sat_l(j,g,D) → ¬ entry_sat_l(n,y,g)⟫

theoremₛ large_set (hw : M.IsOmega w) (closed' : Closed_d pairs w μ R F S D)
    (hu : ent h U F) (filter : Free pairs w U)
    (align : Aligned_d M R h f z) (base : key z s v c) (hm : M.mem m w)
    (gv : func v m μ) (stem : word w r)
    (fit : Accepts M D z r) :
    ∃ B, M.mem B U ∧ ∀ k, M.mem k B → ∀ p, ent k p f →
      ∀ n y, ent n y r → ¬ ent n y s → ∀ i, M.mem i m →
        ∀ j g, Position_d M p i j → ent j g D → ¬ ent n y g := by
  obtain_dep ⟨l,hl,gr⟩ := stem
  obtainₛ A,diff := ⟪a ∈ r | a ∉ s⟫
  obtainₛ T,box := ⟪A × m⟫ using pairs
  have fr := finite_graph Z hw ⟨l,hl,reflexive_size Z l⟩ gr
  have fa := ZF.finite_subset_l pairs zf fr (Y := A) (fun a ha => ((diff a).mp ha).1)
  have ft := ZF.finite_product_l pairs zf hw fa ⟨m,hm,reflexive_size Z m⟩ box
  let ρ := ((Definable.nilEnv w).push D).push f
  let φ : BinarySchema 2 := {
    code := closedₛ safe_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel t E : φ.denote ρ t E ↔ Safe_d M D f t E :=
    readₛ safe_sat_l M Z.1 ((ρ.push t).push E)
      (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨B,hb,good⟩ := common_set Z hw filter ft φ ρ (by
    intro t ht
    obtain_dep ⟨a,ha,i,hi,tag⟩ := (box t).mp ht
    obtain ⟨ar,ns⟩ := (diff a).mp ha
    obtain_dep ⟨n,y,ny⟩ := gr.1.1 a ar
    have digit : ent n y r := ⟨a,ny,ar⟩
    have hn := (hw.isOrdinal kp).transitive l hl n (gr.input_mem_of_pairMember digit)
    have avoid : Avoid_d M D z n y := by
      apply (fit.2 n y digit).resolve_left
      intro old
      obtain ⟨b,tg,bs⟩ := (graph_iff base).mp old
      exact ns (kpair_unique_l M Z.1 tg ny ▸ bs)
    obtain_dep ⟨j,hj,ij⟩ := gv.2.2 i hi
    have pos := (position_iff base).mpr ij
    obtain_dep ⟨u,code,col⟩ := align i j pos
    obtain_dep ⟨_,fn⟩ := closed'.1.1
    obtain_dep ⟨g,_,jg⟩ := fn.2.2 j hj
    obtain_dep ⟨E,he,yes⟩ := closed'.2.2 h u j U g code hu jg n hn y
      (gr.output_mem_of_pairMember digit) (avoid j g ⟨i,pos⟩ jg)
    refine ⟨E,he,(rel t E).mpr ?_⟩
    intro a' i' n' y' tag' ny'
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag tag'
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M ny ny'
    intro k hk p j' g' pk pj eg bit
    exact yes k hk ⟨j',g',col k p j' pk pj,eg,bit⟩)
  refine ⟨B,hb,?_⟩
  rintro k hk p kp' n y ⟨a,ny,ar⟩ no i hi
  obtain_dep ⟨t,tag⟩ := (pairs).total a i
  obtain_dep ⟨E,ok,ke⟩ := good k hk t ((box t).mpr
    ⟨a,(diff a).mpr ⟨ar,fun h => no ⟨a,ny,h⟩⟩,i,hi,tag⟩)
  exact fun j g => (rel t E).mp ok a i n y tag ny k ke p j g kp'

end Guardrail.Eventual
end InfinitaryCombinatorics.CountableSupport
