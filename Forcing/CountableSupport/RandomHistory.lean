import RandomThin

/-! Internal dependent choice and transitive inheritance of the columns. -/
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

variable (M : Structure.{u}) in
set_predicate Back_d / back_m (F G) in M :=
  ⟪∀ y ∈ G, ∃ z ∈ F, ∃ t p h s q g, tag_sat_l(z,t,p,h) ∧ tag_sat_l(y,s,q,g) ∧
    t ⊆ s ∧ q ⊆ p ∧ h ⊆ g⟫

theorem back_step (a : Move_d pairs w S A T B R Q V o σ i F G) : Back_d M F G := by
  obtain_dep ⟨_,_,_,_,_,_,_,_,all⟩ := a
  intro y hy
  obtain_dep ⟨z,hz,_,_,_,t,p,h,s,q,g,c,d,hg,_,sub,_,u,_,tu,us,_⟩ := all y hy
  exact ⟨z,hz,t,p,h,s,q,g,c,d,Miller.go (Fseq_end_d.subset_l pairs tu) us,sub.1,hg⟩

theorem back_trans (a : Back_d M F G) (b : Back_d M G H) : Back_d M F H := by
  intro y hy
  obtain_dep ⟨z,hz,t,p,h,s,q,g,c,d,ts,qp,hg⟩ := b y hy
  obtain_dep ⟨x,hx,v,r,l,u,a,b,e,f,vu,ar,lb⟩ := a z hz
  obtain ⟨rfl,rfl,rfl⟩ := tag_eq f c
  exact ⟨x,hx,v,r,l,s,q,g,e,d,Miller.go vu ts,Miller.go qp ar,Miller.go lb hg⟩

theoremₛ ancestry (hw : M.IsOmega w) (seq : func U w Y)
    (step : ∀ i j F G, M.SuccessorOf j i → ent i F U → ent j G U →
      Move_d pairs w S A T B R Q V o σ i F G) :
    ∀ i j F G, M.mem i j → ent i F U → ent j G U → Back_d M F G := by
  let φ : BinarySchema 0 := { code := closedₛ back_m (.bound 1) .newest }
  have rel a b : φ.denote (Definable.nilEnv w) a b ↔ Back_d M a b :=
    readₛ back_sat_l M Z.1 (((Definable.nilEnv w).push a).push b) (.bound 1) .newest
  have chain := ZF.rel_chain_l pairs zf φ (Definable.nilEnv w) hw seq
    (fun a b c _ _ _ h g => (rel a c).mpr (back_trans ((rel a b).mp h) ((rel b c).mp g)))
    (fun i j F G ij fi gj => (rel F G).mpr (back_step Z (step i j F G ij fi gj)))
  exact fun i j F G ij fi gj => (rel F G).mp (chain i j F G ij fi gj)

/-- The projected run can be fed directly to both fusion theorems.
The extra sequence U remembers the particular list fixed at each node. -/
structure Play (J : kpair_convention_l.Interpretation M)
    (w S A T B R Q N I V o σ X H U p z : M.Domain) : Prop where
  run : Miller.Run J w B R N o X H p
  labels : ∀ i L, ent i L H → ∃ F, ent i F U ∧ M.IsSetFunctionFromTo J F L V
  sub : ∀ i F, ent i F U → M.MemberSubset F I
  first : ∀ F, ent o F U → M.mem z F
  step : ∀ i j F G, M.SuccessorOf j i → ent i F U → ent j G U →
    Move_d J w S A T B R Q V o σ i F G
  back : ∀ i j F G, M.mem i j → ent i F U → ent j G U → Back_d M F G

theoremₛ labelled (hw : M.IsOmega w) (m : aux) (trees : Trees M w S A T B)
    (space : spaceD) (good : pool) (hull : Hsub_d pairs w χ τ N)
    (rect : prod W S A) (bound : ∀ h, Flags_d pairs w Q h → M.mem h V)
    (empty : ∀ a, ¬ M.mem a o) (an : M.mem A N) (inj : M.IsSetInjectionFromTo pairs σ N w)
    (hn : M.mem H N) (hq : M.mem H Q) (start : Level_d pairs w B N I W V F) :
    ∃ U Y, func U w Y ∧ (∀ i G, ent i G U → Level_d pairs w B N I W V G) ∧
      ent o F U ∧ ∀ i j G K, M.SuccessorOf j i → ent i G U → ent j K U →
        Move_d pairs w S A T B R Q V o σ i G K := by
  obtainₛ Y,cut := ⟪G ∈ 𝒫(I) | level_sat_l(w,B,N,I,W,V,G)⟫ using pairs
  let ρ := ((((((((((Definable.nilEnv w).push w).push S).push A).push T).push B).push R).push Q).push V).push o).push σ
  let φ : UnarySchema (10+2) := {
    code := closedₛ move_m (.bound 12) (.bound 11) (.bound 10) (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel i G K : φ.denote ((ρ.push i).push G) K ↔ Move_d pairs w S A T B R Q V o σ i G K :=
    readₛ move_sat_l pairs Z.1 (((ρ.push i).push G).push K)
      (.bound 12) (.bound 11) (.bound 10) (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨U,f,init,steps⟩ := ZFC.indexed_choice_l pairs Z φ ρ hw ((cut F).mpr ⟨start.1,start⟩) (by
    intro i G _ hg
    obtain_dep ⟨D',K,dn,dense,kn,kq,want⟩ := demand Z trees an inj hn hq i
    obtain_dep ⟨L,l,step⟩ := advance Z hw m trees space good hull rect bound empty dn dense kn kq
      want ((cut G).mp hg).2
    exact ⟨L,(cut L).mpr ⟨l.1,l⟩,(rel i G L).mpr step⟩)
  exact ⟨U,Y,f,fun _ G e => ((cut G).mp (f.output_mem_of_pairMember e)).2,init o empty,
    fun i j G K ij ig jk => (rel i G K).mp (steps i j G K ij ig jk)⟩

end RandomTree
end InfinitaryCombinatorics.CountableSupport
