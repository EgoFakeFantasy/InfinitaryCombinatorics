import MicroOperator

/-! # Values of the transfinite recursion

Use the upstream recursion schema with the ground's ω as its one
parameter. A row is independent of the history used to reach it.
In particular, every earlier row in a history is the actual one. -/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Fine
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
open InfinitaryCombinatorics.Jensen.Square
variable {ω U V B D W R s t r v X Y T j m n p q a b x y z w i k e f β d c u l α A C L N E F P Q h o G H J K O S γ δ η ξ  : M.Domain}
open YesMetaZFC.SetTheory.Internal

def oper_s : BinarySchema 1 where
  code := closedₛ oper_m (.bound 2) (.bound 1) .newest

theoremₛ oper_read (hE : Extensional M) (ρ : Env M 1) :
    oper_s.denote ρ = Oper_d (ρ.bound 0) := by
  funext F w
  exact propext (by
    simp only [schema_read, oper_s]
    exact oper_sat_l hE ((ρ.push F).push w) (.bound 2) (.bound 1) .newest)

section
variable (I : kpair_convention_l.Interpretation M) (hE : Extensional M)

set_predicate AtRow_d / atRow_m (ω γ w) in M using I, hE, oper_s,
    (fun v : Fin 1 → M.Domain => Oper_d (v 0)), (oper_read hE) :=
  ⟪Formula.satisfies_recursion_read_l(rowₛ[ω], γ, w)⟫

set_predicate Micro_d / micro_m (ω γ U L) in M using I :=
  ⟪∃ w, AtRow_d(ω,γ,w) ∧ kpair_sat_l(w,U,L)⟫

set_predicate Layer_d / layer_m (ω γ U L) in M using I :=
  ⟪Incl_d(ω,γ) ∧ Micro_d(ω,γ,U,L)⟫

end

variable {Z : M.Models ZF}

theoremₛ atRow_ex (Z : M.Models ZF) (ω : M.Domain) (go : M.IsOrdinal γ) :
    ∃ w, AtRow_d (pairs Z) ω γ w := by
  let ρ : Env M 1 := ⟨fun _ => ω,fun _ => ω⟩
  have e : oper_s.denote ρ = Oper_d ω := oper_read Z.1 ρ
  have t := oper_total Z ω
  rw [← e] at t
  have r := ZF.recursionValue_exists Z (pairs Z) ρ oper_s t go
  rw [e] at r
  exact r

theoremₛ AtRow_d.unique (h : AtRow_d (pairs Z) ω γ w) (g : AtRow_d (pairs Z) ω γ v) :
    w = v := by
  let ρ : Env M 1 := ⟨fun _ => ω,fun _ => ω⟩
  have e : oper_s.denote ρ = Oper_d ω := oper_read Z.1 ρ
  have t := oper_total Z ω
  rw [← e] at t
  have uq := @ZF.recursionValue_unique M Z _ (pairs Z) 1 ρ oper_s t γ w v
  rw [e] at uq
  exact uq h g

theoremₛ micro_ex (Z : M.Models ZF) (ω : M.Domain) (go : M.IsOrdinal γ) :
    ∃ U L, Micro_d (pairs Z) ω γ U L := by
  obtain ⟨w,h⟩ := atRow_ex Z ω go
  have g := h
  obtain ⟨F,_,_,U,L,_,_,k⟩ := g
  exact ⟨U,L,w,h,k⟩

theoremₛ layer_ex (Z : M.Models ZF) (go : M.IsOrdinal γ) (wg : M.MemberSubset ω γ) :
    ∃ U L, Layer_d (pairs Z) ω γ U L := by
  obtain ⟨U,L,h⟩ := micro_ex Z ω go
  exact ⟨U,L,wg,h⟩

theoremₛ Micro_d.unique (h : Micro_d (pairs Z) ω γ U L) (g : Micro_d (pairs Z) ω γ V N) :
    U = V ∧ L = N := by
  obtain ⟨w,a,p⟩ := h
  obtain ⟨v,b,q⟩ := g
  obtain rfl := a.unique b
  exact kpair_injective_l M p q

theoremₛ Layer_d.unique (h : Layer_d (pairs Z) ω γ U L) (g : Layer_d (pairs Z) ω γ V N) :
    U = V ∧ L = N := h.2.unique g.2

theoremₛ Micro_d.ord (h : Micro_d (pairs Z) ω γ U L) : M.IsOrdinal γ := by
  obtain ⟨_,⟨_,s,_⟩,_⟩ := h
  exact s.1.1

theoremₛ Layer_d.ord (h : Layer_d (pairs Z) ω γ U L) : M.IsOrdinal γ := h.2.ord

theoremₛ Micro_d.history (h : Micro_d (pairs Z) ω γ U L) :
    ∃ F, Form_d ω F γ U L ∧
      ∀ δ V N, Table_d F δ V N ↔ M.mem δ γ ∧ Micro_d (pairs Z) ω δ V N := by
  obtain ⟨w,⟨F,run,δ,Y,R,dom,a,q⟩,k⟩ := h
  obtain rfl := Z.1.eq_of_same_members γ δ fun x => (run.1.2.2 x).trans (dom x).symm
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M k q
  refine ⟨F,a,?_⟩
  intro δ V N
  constructor
  · rintro ⟨v,e,p⟩
    have dg := (run.1.2.2 δ).mpr ⟨v,e⟩
    exact ⟨dg,v,run.recursionValue_of_pairMember dg e,p⟩
  rintro ⟨dg,w',r,p⟩
  obtain ⟨v,e⟩ := (run.1.2.2 δ).mp dg
  have eq := r.unique (run.recursionValue_of_pairMember dg e)
  exact ⟨v,e,eq ▸ p⟩

theoremₛ Micro_d.start (h : Micro_d (pairs Z) ω γ U L) (lt : ¬ M.mem ω γ) :
    U = ω ∧ BaseOrder_d ω L := by
  obtain ⟨_,f,_⟩ := h.history
  exact (f.resolve_right fun g => lt g.1).2

theoremₛ Layer_d.start (h : Layer_d (pairs Z) ω ω U L) : U = ω ∧ BaseOrder_d ω L :=
  h.2.start (KP.mem_irrefl_d (ZF.modelsKP Z) ω)

theoremₛ Layer_d.next (h : Layer_d (pairs Z) ω γ U L) (g : Layer_d (pairs Z) ω δ V N)
    (wo : M.IsOrdinal ω) (suc : M.SuccessorOf δ γ) : Next_d U V ∧ Sorted_d U L V N := by
  have wg : M.mem ω δ := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) wo h.ord with rfl|l|l
    · exact suc.predecessor_mem
    · exact g.ord.transitive γ suc.predecessor_mem ω l
    exact (KP.mem_irrefl_d (ZF.modelsKP Z) γ (h.1 γ l)).elim
  obtain ⟨F,r,read⟩ := g.2.history
  obtain ⟨_,a⟩ := r.resolve_left fun t => t.1 wg
  have l : LastRow_d F δ U L := ⟨γ,suc,h.ord,(read _ _ _).mpr ⟨suc.predecessor_mem,h.2⟩⟩
  obtain ⟨Y,R,⟨ξ,t,_,x⟩,p⟩ := a.resolve_right fun u => u.1 ⟨U,L,l⟩
  obtain rfl := suc.predecessor_eq Z.1 h.ord t
  obtain ⟨rfl,rfl⟩ := h.2.unique ((read _ _ _).mp x).2
  exact p


end InfinitaryCombinatorics.Jensen.Fine
