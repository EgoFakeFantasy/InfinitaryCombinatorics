import MicroNames

/-! # Ordering a successor by the first occurrence

The order is on values. A value can have many names. Using the
least one gives a genuine well-order extending the old order as
an initial segment. -/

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

set_predicate Graph_d / graph_m (L) in M :=
  ⟪∀ p ∈ L, ∃ x y, kpair_sat_l(p,x,y)⟫

set_predicate Sorted_d / sorted_m (U L V N) in M :=
  ⟪Graph_d(N) ∧ ∀ w v, Rd_entry_d(w,v,N) ↔
    w ∈ V ∧ v ∈ V ∧ EarlierName_d(U,L,w,v)⟫

set_predicate Grows_d / grows_m (U L V N) in M :=
  ⟪Incl_d(U,V) ∧ ∀ x ∈ U, ∀ y ∈ V,
    (Rd_entry_d(x,y,N) ↔ (y ∉ U ∨ Rd_entry_d(x,y,L)))⟫

set_predicate FirstZero_d / firstZero_m (U L) in M :=
  ⟪∀ i ∈ U, num_sat_l[0] (i) → ∀ x ∈ U, Same_d(i,x) ∨ Rd_entry_d(i,x,L)⟫

theoremₛ Graph_d.eq (g : Graph_d L) (Z : M.Models ZF) (h : Graph_d R)
    (e : ∀ x y, Rd_entry_d x y L ↔ Rd_entry_d x y R) : L = R :=
  Structure.IsSetRelation.eq_of_pairMember_iff (𝕀 := pairs Z) Z.1 g h e

theoremₛ sorted_ex (Z : M.Models ZF) (U L V : M.Domain) : ∃ N, Sorted_d U L V N := by
  let I := pairs Z
  obtainₛ N, rel, r := ⟪w, v ∈ V | EarlierName_d(U,L,w,v)⟫ using I
  exact ⟨N,rel.1,r⟩

theoremₛ Sorted_d.unique (h : Sorted_d U L V N) (Z : M.Models ZF)
    (g : Sorted_d U L V R) : N = R :=
  h.1.eq Z g.1 fun x y => (h.2 x y).trans (g.2 x y).symm

theoremₛ Sorted_d.test (s : Sorted_d U L V N) (o : Order L U)
    (step : Next_d U V) (h : Low_d U L w i x y) (g : Low_d U L v k a b) :
    Rd_entry_d w v N ↔ Lex_d L i x y k a b :=
  (s.2 w v).trans ⟨fun p => (EarlierName_d.test h g o).mp p.2.2,fun l =>
    ⟨(step _).mpr ⟨_,_,_,h.1⟩,(step _).mpr ⟨_,_,_,g.1⟩,(EarlierName_d.test h g o).mpr l⟩⟩

theoremₛ Sorted_d.order (s : Sorted_d U L V N) (Z : M.Models ZF)
    (o : Order L U) (step : Next_d U V) : Order N V := by
  have low := fun w => low_ex Z o step (w := w)
  refine ⟨?_,?_,?_,?_⟩
  · intro w wv e
    obtain ⟨i,x,y,h⟩ := low w wv
    exact h.1.irrefl o ((s.test o step h h).mp e)
  · intro w v u wv vv uv a b
    obtain ⟨_,_,_,h⟩ := low w wv
    obtain ⟨_,_,_,g⟩ := low v vv
    obtain ⟨_,_,_,f⟩ := low u uv
    exact (s.test o step h f).mpr (h.1.trans g.1 f.1 o
      ((s.test o step h g).mp a) ((s.test o step g f).mp b))
  · intro w v wv vv
    obtain ⟨i,x,y,h⟩ := low w wv
    obtain ⟨k,a,b,g⟩ := low v vv
    rw [s.test o step h g,s.test o step g h]
    apply (h.1.compare g.1 o).imp_left
    rintro ⟨rfl,rfl,rfl⟩
    exact h.1.2.2.2.unique Z g.1.2.2.2
  · intro T sub ne
    obtain ⟨w,wt,i,x,y,h,m⟩ := min_name Z o step sub ne
    refine ⟨w,wt,fun v vt => ?_⟩
    obtain ⟨k,a,b,g⟩ := low v (sub _ vt)
    rcases h.1.compare g.1 o with ⟨rfl,rfl,rfl⟩|l|l
    · exact .inl (h.1.2.2.2.unique Z g.1.2.2.2)
    · exact .inr ((s.test o step h g).mpr l)
    exact (m v vt k a b g.1 l).elim

theoremₛ low_old (Z : M.Models ZF) (tr : M.TransitiveSet U) (o : Order L U)
    (zero : FirstZero_d U L) (t : Num_d 0 i) (iu : M.mem i U) (xu : M.mem x U) :
    Low_d U L x i x i := by
  have none : ∀ k, M.mem k U → ¬ Rd_entry_d k i L := by
    intro k ku l
    rcases zero i iu t k ku with rfl|lt
    · exact o.irr _ iu l
    exact o.asymm ku iu l lt
  refine ⟨⟨iu,xu,iu,draw_old Z tr t xu⟩,?_⟩
  rintro k a b g (l|⟨rfl,l⟩)
  · exact none _ g.1 l
  have eq := g.2.2.2.unique Z (draw_old Z tr t g.2.1)
  subst a
  exact l.elim (o.irr _ xu) fun e => none _ g.2.2.1 e.2

theoremₛ Sorted_d.grows (s : Sorted_d U L V N) (Z : M.Models ZF) (hw : M.IsOmega ω)
    (g : Stage_d ω γ U) (o : Order L U) (zero : FirstZero_d U L)
    (step : Next_d U V) : Grows_d U L V N := by
  obtain ⟨i,t,iu⟩ := g.tag Z hw 0
  refine ⟨step.sub Z hw g,fun x xu y yv => ?_⟩
  have h := low_old Z g.2.1 o zero t iu xu
  classical
  by_cases yu : M.mem y U
  · rw [s.test o step h (low_old Z g.2.1 o zero t iu yu)]
    refine ⟨?_,fun e => .inr ⟨rfl,.inl (e.resolve_left fun n => n yu)⟩⟩
    rintro (l|⟨_,l|⟨_,l⟩⟩)
    · exact (o.irr _ iu l).elim
    · exact .inr l
    exact (o.irr _ iu l).elim
  obtain ⟨k,a,b,f⟩ := low_ex Z o step yv
  refine ⟨fun _ => .inl yu,fun _ => (s.test o step h f).mpr (.inl ?_)⟩
  apply (zero i iu t k f.1.1).resolve_left
  rintro rfl
  exact yu ((f.1.2.2.2.unique Z (draw_old Z g.2.1 t f.1.2.1)).symm ▸ f.1.2.1)

theoremₛ Grows_d.test (g : Grows_d U L V N) (xu : M.mem x U) (yu : M.mem y U) :
    Rd_entry_d x y N ↔ Rd_entry_d x y L :=
  (g.2 x xu y (g.1 y yu)).trans ⟨fun e => e.resolve_left fun n => n yu,Or.inr⟩

theoremₛ Grows_d.zero (g : Grows_d U L V N) (Z : M.Models ZF)
    (hw : M.IsOmega ω) (sub : M.MemberSubset ω U) (z : FirstZero_d U L) :
    FirstZero_d V N := by
  classical
  intro i _ t x xv
  have iu := sub i (num_mem_l Z.1 hw t)
  by_cases xu : M.mem x U
  · exact (z i iu t x xu).imp_right (g.test iu xu).mpr
  exact .inr ((g.2 _ iu _ xv).mpr (.inl xu))


end InfinitaryCombinatorics.Jensen.Fine
