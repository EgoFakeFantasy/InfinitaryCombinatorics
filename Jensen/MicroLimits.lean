import MicroRecursion

/-! # Limit rows

At a limit strictly above ω the auxiliary repetitions of the first
row disappear. Every point, and every comparison between two points,
comes from an actual earlier layer. -/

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

theoremₛ succ_iff (Z : M.Models ZF) (s : M.SuccessorOf δ γ) (x : M.Domain) :
    M.mem x δ ↔ M.mem x γ ∨ x = γ :=
  (s x).trans (or_congr Iff.rfl
    ⟨Z.1.eq_of_same_members x γ,by rintro rfl; exact fun _ => Iff.rfl⟩)

theoremₛ no_succ (Z : M.Models ZF) (lim : M.IsLimitOrdinal δ) (s : M.SuccessorOf δ γ) :
    False := by
  obtain ⟨x,h,k⟩ := lim.2.2 γ s.predecessor_mem
  rcases (succ_iff Z s x).mp h with xg|rfl
  · exact KP.mem_irrefl_d (ZF.modelsKP Z) x ((lim.1.mem h).transitive _ k _ xg)
  exact KP.mem_irrefl_d (ZF.modelsKP Z) x k

theoremₛ ordinal_step (Z : M.Models ZF) (o : M.IsOrdinal γ) (ne : ∃ x, M.mem x γ) :
    (∃ δ, M.mem δ γ ∧ M.SuccessorOf γ δ) ∨ M.IsLimitOrdinal γ := by
  apply Classical.or_iff_not_imp_left.mpr
  refine fun ns => ⟨o,ne,fun δ d => ?_⟩
  apply Classical.byContradiction
  intro n
  apply ns
  refine ⟨δ,d,fun x => ⟨fun h => ?_,fun e => ?_⟩⟩
  · rcases o.compare_eq_l Z.1 h d with rfl|l|l
    · exact Or.inr fun _ => Iff.rfl
    · exact .inl l
    exact (n ⟨x,h,l⟩).elim
  exact e.elim (o.transitive δ d x) fun eq => (Z.1.eq_of_same_members _ _ eq).symm ▸ d

variable {Z : M.Models ZF}

theoremₛ Layer_d.cases (h : Layer_d (pairs Z) ω γ U L) (wo : M.IsOrdinal ω) :
    γ = ω ∨ (∃ δ V N, M.mem δ γ ∧ Layer_d (pairs Z) ω δ V N ∧
      M.SuccessorOf γ δ ∧ Next_d V U ∧ Sorted_d V N U L) ∨
    M.mem ω γ ∧ M.IsLimitOrdinal γ := by
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) wo h.ord with rfl|l|l
  · exact .inl rfl
  · rcases ordinal_step Z h.ord ⟨ω,l⟩ with ⟨δ,d,s⟩|lim
    · obtain ⟨V,N,p⟩ := layer_ex Z (h.ord.mem d)
        (or_sub (h.ord.mem d) ((succ_iff Z s ω).mp l).symm)
      exact .inr (.inl ⟨δ,V,N,d,p,s,p.next h wo s⟩)
    exact .inr (.inr ⟨l,lim⟩)
  exact (KP.mem_irrefl_d (ZF.modelsKP Z) γ (h.1 _ l)).elim

structure LimitRows (Z : M.Models ZF) (ω γ U L : M.Domain) : Prop where
  wg : M.mem ω γ
  lim : M.IsLimitOrdinal γ
  points : ∀ x, M.mem x U ↔
    ∃ δ V N, M.mem δ γ ∧ Layer_d (pairs Z) ω δ V N ∧ M.mem x V
  edges : ∀ x y, Rd_entry_d x y L ↔
    ∃ δ V N, M.mem δ γ ∧ Layer_d (pairs Z) ω δ V N ∧ M.mem x V ∧ M.mem y V ∧ Rd_entry_d x y N

theoremₛ Layer_d.limit (h : Layer_d (pairs Z) ω γ U L) (wo : M.IsOrdinal ω)
    (wg : M.mem ω γ) (lim : M.IsLimitOrdinal γ) : LimitRows Z ω γ U L := by
  obtain ⟨F,r,read⟩ := h.2.history
  obtain ⟨_,a⟩ := r.resolve_left fun t => t.1 wg
  have pool : Pool_d F U L :=
    (a.resolve_left fun ⟨_,_,⟨_,s,_⟩,_⟩ => no_succ Z lim s).2
  have old : ∀ {δ V N}, Table_d F δ V N →
      ∃ ξ, M.mem ξ γ ∧ Layer_d (pairs Z) ω ξ V N := by
    intro δ V N t
    obtain ⟨dg,v⟩ := (read _ _ _).mp t
    classical
    by_cases wd : M.MemberSubset ω δ
    · exact ⟨δ,dg,wd,v⟩
    obtain ⟨Y,R,p⟩ := layer_ex Z wo (sub_id ω)
    have n : ¬ M.mem ω δ := fun l => wd (v.ord.transitive _ l)
    obtain ⟨rfl,b⟩ := v.start n
    obtain ⟨rfl,c⟩ := p.start
    obtain rfl := b.unique Z c
    exact ⟨_,wg,p⟩
  have points x : M.mem x U ↔
      ∃ δ V N, M.mem δ γ ∧ Layer_d (pairs Z) ω δ V N ∧ M.mem x V := by
    rw [pool.1 x]
    constructor
    · rintro ⟨_,V,N,t,v⟩
      obtain ⟨ξ,k,l⟩ := old t
      exact ⟨ξ,V,N,k,l,v⟩
    rintro ⟨δ,V,N,d,l,v⟩
    exact ⟨δ,V,N,(read _ _ _).mpr ⟨d,l.2⟩,v⟩
  refine ⟨wg,lim,points,fun x y => ?_⟩
  rw [pool.2.2 x y]
  constructor
  · rintro ⟨_,_,_,V,N,t,b⟩
    obtain ⟨ξ,k,l⟩ := old t
    exact ⟨ξ,V,N,k,l,b⟩
  rintro ⟨δ,V,N,d,l,xv,yv,e⟩
  exact ⟨(points x).mpr ⟨δ,V,N,d,l,xv⟩,(points y).mpr ⟨δ,V,N,d,l,yv⟩,
    δ,V,N,(read _ _ _).mpr ⟨d,l.2⟩,xv,yv,e⟩


end InfinitaryCombinatorics.Jensen.Fine
