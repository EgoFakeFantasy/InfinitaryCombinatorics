import Intermediate

/-! Complete suborders of internal forcing notions and the corresponding intermediate models. -/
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

/- Complete suborder in the common-condition presentation of a
matrix. Membership in the condition set excludes its zero marker by
foundation. The last clause gives reductions for arbitrary conditions
in the larger order, including those outside the smaller set. -/
variable (M : Structure.{u}) in
set_predicate Complete_d / complete_m (B R D V) in M :=
  ⟪B ⊆ D ∧
    (∀ p ∈ B, ∀ q ∈ B, entry_sat_l(p,q,V) ↔ entry_sat_l(p,q,R)) ∧
    (∀ p ∈ B, ∀ q ∈ B, cmp_sat_l(D,V,D,p,q) ↔ cmp_sat_l(B,R,B,p,q)) ∧
    ∀ x ∈ D, ∃ p ∈ B, ∀ q ∈ B, entry_sat_l(q,p,R) → cmp_sat_l(D,V,D,x,q)⟫

include Z in
theoremₛ nz (h : M.mem x X) : x ≠ X :=
  fun e => KP.mem_irrefl_d kp X (e ▸ h)

include Z in
/-- Equivalent to the upstream intrinsic regular embedding for the
identity graph. This gives the full transport of names and filters. -/
theoremₛ complete_iff :
    Complete_d M B R D V ↔ ∃ f, (∀ p q, ent p q f ↔ M.mem p B ∧ q = p) ∧
      Reg_embed_d M B R B D V D f := by
  constructor
  · rintro ⟨sub,le,compat,reduce⟩
    obtainₛ f,graph,eq := ⟪p, q ∈ B | q = p⟫ using pairs
    have law p q : ent p q f ↔ M.mem p B ∧ q = p := by
      refine (eq p q).trans ?_
      exact ⟨fun h => ⟨h.1,h.2.2⟩,fun ⟨hp,e⟩ => ⟨hp,e.symm ▸ hp,e⟩⟩
    refine ⟨f,law,⟨graph.1,fun p hp _ => ⟨p,(law p p).mpr ⟨hp,rfl⟩⟩,?_,?_,?_,?_,?_,?_⟩⟩
    · intro p q pq
      obtain ⟨hp,equ⟩ := (law p q).mp pq
      subst q
      exact ⟨hp,nz Z hp,sub p hp,nz Z (sub p hp)⟩
    · exact fun p x y px py => ((law p x).mp px).2.trans ((law p y).mp py).2.symm
    · exact fun p q x px qx => ((law p x).mp px).2.symm.trans ((law q x).mp qx).2
    · intro p q x y px qy
      obtain ⟨hp,equ⟩ := (law p x).mp px
      subst x
      obtain ⟨hq,equ⟩ := (law q y).mp qy
      subst y
      exact le p hp q hq
    · intro p q x y px qy
      obtain ⟨hp,equ⟩ := (law p x).mp px
      subst x
      obtain ⟨hq,equ⟩ := (law q y).mp qy
      subst y
      exact compat p hp q hq
    intro x hx _
    obtain_dep ⟨p,hp,red⟩ := reduce x hx
    refine ⟨p,hp,nz Z hp,?_⟩
    intro q y qy qp
    obtain ⟨hq,equ⟩ := (law q y).mp qy
    subst y
    exact red q hq qp
  rintro ⟨f,law,reg⟩
  have entry p (hp : M.mem p B) := (law p p).mpr ⟨hp,rfl⟩
  refine ⟨fun p hp => (reg.domain p p (entry p hp)).2.2.1,
    fun p hp q hq => reg.order p q p q (entry p hp) (entry q hq),
    fun p hp q hq => reg.compat p q p q (entry p hp) (entry q hq),?_⟩
  intro x hx
  obtain_dep ⟨p,hp,_,red⟩ := reg.reduction x hx (nz Z hx)
  exact ⟨p,hp,fun q hq => red q q (entry q hq)⟩

theoremₛ of_link (link : Row_link_d pairs α B R D V) : Complete_d M B R D V :=
  (complete_iff Z).mpr (row_link_embed_l zf link)

include Z in
theoremₛ trans (L : order D V D) (h : Complete_d M B R C S)
    (g : Complete_d M C S D V) : Complete_d M B R D V := by
  obtain_dep ⟨f,hf,r⟩ := (complete_iff Z).mp h
  obtain_dep ⟨k,hk,s⟩ := (complete_iff Z).mp g
  obtain_dep ⟨i,hi,reg⟩ := reg_embed_comp_l zf L r s
  apply (complete_iff Z).mpr
  refine ⟨i,?_,reg⟩
  intro p x
  rw [hi]
  constructor
  · rintro ⟨q,pq,qx⟩
    obtain ⟨hp,equ⟩ := (hf p q).mp pq
    subst q
    exact ⟨hp,((hk p x).mp qx).2⟩
  rintro ⟨hp,equ⟩
  subst x
  exact ⟨p,(hf p p).mpr ⟨hp,rfl⟩,(hk p p).mpr ⟨h.1 p hp,rfl⟩⟩

theoremₛ model (O : order B R B) (L : order D V D)
    (sub : Complete_d M B R D V) (gen : Generic_d M D V D Ω) :
    ∃ j, PrefixMap Z B R D V Ω j := by
  obtain_dep ⟨f,graph,reg⟩ := (complete_iff Z).mp sub
  have meet := reg.pull_inhabited_l O zf gen
  have maps := stage_extension_l O L zf reg gen meet
  have cut := reg_generic_l O L zf reg gen meet
  rw [pull_eq graph Ω] at maps cut
  obtain_dep ⟨j,vals,full,inj⟩ := maps
  exact ⟨j,cut,preserves_zfc_l O Z cut,inj,full,
    fun a s val => vals a s s val (nmap_identity_l zf graph (qval_name_l val))⟩

end Matrix
end InfinitaryCombinatorics.CountableSupport
