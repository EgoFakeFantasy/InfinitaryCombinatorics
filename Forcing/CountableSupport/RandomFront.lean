import RandomSurvivors

/-! Attach persistent test lists to the existing Miller fronts. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace RandomTree
open RandomCode CantorMass RowQuotient RandomGame YesMetaZFC.SetTheory.Internal YesMetaZFC.SetTheory.Descriptive
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M
local_alias "aux" => Miller.Poset_d pairs w B R S
local_alias "order" => TreeFactor.TreeOrder_d (M := M) Laver.test w A T S
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "pool" => Pool_d pairs w S A B T D Q E J x k N I
local_alias "spaceD" => Arena_d pairs w A Q D

variable (J : kpair_convention_l.Interpretation M) in
/-- F is a function on the ordinary Miller front L. Each graph
element is itself a viable position. Functionality identifies the
inherited list even when a node can be reached in several ways. -/
set_predicate Level_d / level_m (w B N I W V F) in M using J :=
  ⟪F ⊆ I ∧ ∃ L, L ⊆ W ∧ Miller.front_sat_l(w,B,N,L) ∧
    Formula.satisfies_isFunctionFromTo_iff(F,L,V)⟫

theorem domain (f : func F L V) (g : func F K V) : L = K := by
  apply Z.1.eq_of_same_members
  intro a
  constructor
  · intro h
    obtain_dep ⟨_,_,e⟩ := f.2.2 a h
    exact g.input_mem_of_pairMember e
  intro h
  obtain_dep ⟨_,_,e⟩ := g.2.2 a h
  exact f.input_mem_of_pairMember e

theorem tag_entry (f : func F L V) (hz : M.mem z F) (a : Tag_d M z t p h) :
    ent t p L := by
  obtain_dep ⟨b,zb,bt⟩ := a
  exact ⟨b,bt,f.input_mem_of_pairMember ⟨z,zb,hz⟩⟩

theorem entry_tag (f : func F L V) (tp : ent t p L) :
    ∃ z h, M.mem z F ∧ Tag_d M z t p h := by
  obtain_dep ⟨a,ta,ha⟩ := tp
  obtain_dep ⟨h,_,z,za,hz⟩ := f.2.2 a ha
  exact ⟨z,h,hz,a,za,ta⟩

theorem unique_flags (f : func F L V) (hz : M.mem z F) (hy : M.mem y F)
    (c : Tag_d M z t p h) (d : Tag_d M y t p g) : h = g := by
  obtain_dep ⟨a,za,ta⟩ := c
  obtain_dep ⟨b,yb,tb⟩ := d
  have eq := kpair_unique_l M Z.1 ta tb
  subst b
  exact f.1.2 a h g ⟨z,za,hz⟩ ⟨y,yb,hy⟩

theoremₛ bounds (hw : M.IsOmega w) (Q : M.Domain) :
    ∃ V, ∀ g, Flags_d pairs w Q g → M.mem g V := by
  obtainₛ W,pr := ⟪w × Q⟫ using pairs
  obtainₛ V,ps := ⟪𝒫(W)⟫
  refine ⟨V,?_⟩
  rintro g ⟨l,hl,fg⟩
  apply (ps g).mpr
  intro a ha
  obtain_dep ⟨j,H,c⟩ := fg.1.1 a ha
  have e : ent j H g := ⟨a,c,ha⟩
  exact (pr a).mpr ⟨j,(hw.isOrdinal kp).transitive l hl j (fg.input_mem_of_pairMember e),
    H,fg.output_mem_of_pairMember e,c⟩

theoremₛ initial (m : aux) (trees : Trees M w S A T B) (space : spaceD)
    (good : pool) (rect : prod W S A) (bound : ∀ h, Flags_d pairs w Q h → M.mem h V)
    (hz : M.mem z I) (tag' : Tag_d M z t p h) (pn : M.mem p N) :
    ∃ F L, Level_d pairs w B N I W V F ∧ func F L V ∧ M.mem z F ∧
      ∀ s q, ent s q L ↔ s = t ∧ q = p := by
  obtain ⟨hp,tp,split,flags⟩ := data Z space (good z hz).1 tag'
  obtain_dep ⟨a,za,ta⟩ := tag'
  obtain_dep ⟨L,sing⟩ := KP.exists_singleton kp a
  obtainₛ F,f,read := ⟪b ∈ L ↦ g ∈ V | g = h⟫ using pairs
  case bound => exact fun _ _ _ e => e.symm ▸ bound h flags
  have law s q : ent s q L ↔ s = t ∧ q = p := by
    constructor
    · rintro ⟨b,pair,hb⟩
      exact kpair_injective_l M (((sing b).mp hb) ▸ pair) ta
    rintro ⟨rfl,rfl⟩
    exact ⟨a,ta,(sing a).mpr rfl⟩
  have part : M.MemberSubset F I := by
    intro y hy
    obtain_dep ⟨b,g,pair⟩ := f.1.1 y hy
    obtain ⟨hb,rfl⟩ := (read b g).mp ⟨y,pair,hy⟩
    have eq := (sing b).mp hb
    subst b
    exact kpair_unique_l M Z.1 za pair ▸ hz
  have front : Miller.Front_d pairs w B N L := by
    constructor
    · intro s q e
      obtain ⟨rfl,rfl⟩ := (law s q).mp e
      exact ⟨trees.sub _ hp,pn,tp,split⟩
    intro s q u r e d _
    obtain ⟨rfl,rfl⟩ := (law s q).mp e
    obtain ⟨rfl,rfl⟩ := (law u r).mp d
    exact ⟨rfl,rfl⟩
  have aw := (rect a).mpr ⟨t,((m.2.1 p).mp (trees.sub p hp)).1.1 t tp,p,hp,ta⟩
  obtain_dep ⟨y,pair,hy⟩ := (read a h).mpr ⟨(sing a).mpr rfl,rfl⟩
  exact ⟨F,L,⟨part,L,fun b hb => ((sing b).mp hb).symm ▸ aw,front,f⟩,f,
    kpair_unique_l M Z.1 pair za ▸ hy,law⟩

end RandomTree
end InfinitaryCombinatorics.CountableSupport
