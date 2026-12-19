import MicroQuery

/-! # Transitivity and the exact height of a successor

The zeroth operation copies every old element. All new elements
are subsets of U and the ordinal trace of U is one of these
subsets. This puts exactly one new ordinal into the carrier. -/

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

set_predicate Height_d / height_m (U γ) in M :=
  ⟪∀ z, z ∈ γ ↔ z ∈ U ∧ Formula.satisfies_isOrdinal_iff(z)⟫

set_predicate Stage_d / stage_m (ω γ U) in M :=
  ⟪Formula.satisfies_isOrdinal_iff(γ) ∧ Formula.satisfies_isTransitive_iff(U) ∧
    Incl_d(ω,U) ∧ Height_d(U,γ)⟫

theoremₛ Height_d.sub (h : Height_d U γ) : M.MemberSubset γ U :=
  fun x hx => ((h x).mp hx).1

theoremₛ Stage_d.tag (g : Stage_d ω γ U) (Z : M.Models ZF) (hw : M.IsOmega ω)
    (n : Nat) : ∃ i, Num_d n i ∧ M.mem i U := by
  obtain ⟨i,t⟩ := num_exists_l (ZF.modelsKP Z) n
  exact ⟨i,t,g.2.2.1 _ (num_mem_l Z.1 hw t)⟩

theoremₛ Stage_d.out (g : Stage_d ω γ U) (Z : M.Models ZF) : ¬ M.mem γ U :=
  fun a => KP.mem_irrefl_d (ZF.modelsKP Z) γ ((g.2.2.2 γ).mpr ⟨a,g.1⟩)

theoremₛ query_old (Z : M.Models ZF) (t : Num_d 0 i) : Query_d i x y z ↔ M.mem z x := by
  rw [query_iff]
  refine ⟨?_,fun h => .inl ⟨t,h⟩⟩
  rintro (h|h|⟨h,_⟩|⟨a,h,_⟩)
  · exact h.2
  all_goals have := num_injective_l (ZF.modelsKP Z) t h; omega

theoremₛ query_height (Z : M.Models ZF) (t : Num_d 2 i) :
    Query_d i x y z ↔ M.IsOrdinal z := by
  rw [query_iff]
  refine ⟨?_,fun h => .inr (.inr (.inl ⟨t,h⟩))⟩
  rintro (⟨h,_⟩|h|h|⟨a,h,_⟩)
  · have := num_injective_l (ZF.modelsKP Z) t h; omega
  · have := num_injective_l (ZF.modelsKP Z) t h; omega
  · exact h.2
  have := num_injective_l (ZF.modelsKP Z) t h; omega

theoremₛ query_op (Z : M.Models ZF) (a : Fin 10) (t : Num_d (a.val + 3) i) :
    Query_d i x y z ↔ Rd_mem_d (operation a) x y y z := by
  rw [query_iff]
  refine ⟨?_,fun h => .inr (.inr (.inr ⟨a,t,h⟩))⟩
  rintro (⟨h,_⟩|h|⟨h,_⟩|⟨b,h,p⟩)
  · have := num_injective_l (ZF.modelsKP Z) t h; omega
  · have := num_injective_l (ZF.modelsKP Z) t h; omega
  · have := num_injective_l (ZF.modelsKP Z) t h; omega
  have e := num_injective_l (ZF.modelsKP Z) t h
  have : a = b := Fin.ext (Nat.add_right_cancel e)
  exact this.symm ▸ p

theoremₛ draw_ex (Z : M.Models ZF) (U i x y : M.Domain) : ∃ w, Draw_d U i x y w := by
  obtainₛ w, r := ⟪z ∈ U | Query_d(i,x,y,z)⟫
  exact ⟨w,r⟩

theoremₛ Draw_d.sub (h : Draw_d U i x y w) : M.MemberSubset w U :=
  fun z hz => ((h z).mp hz).1

theoremₛ Draw_d.unique (h : Draw_d U i x y w) (Z : M.Models ZF)
    (g : Draw_d U i x y v) : w = v :=
  Z.1.eq_of_same_members w v fun z => (h z).trans (g z).symm

theoremₛ draw_old (Z : M.Models ZF) (tr : M.TransitiveSet U)
    (t : Num_d 0 i) (xu : M.mem x U) : Draw_d U i x y x :=
  fun _ => ⟨fun zx => ⟨tr x xu _ zx,(query_old Z t).mpr zx⟩,
    fun p => (query_old Z t).mp p.2⟩

theoremₛ draw_level (t : Num_d 1 i) : Draw_d U i x y U :=
  fun _ => ⟨fun zu => ⟨zu,query_iff.mpr (.inr (.inl t))⟩,And.left⟩

theoremₛ draw_height (Z : M.Models ZF) (h : Height_d U γ) (t : Num_d 2 i) :
    Draw_d U i x y γ :=
  fun z => (h z).trans (and_congr Iff.rfl (query_height Z t).symm)

theoremₛ next_ex (Z : M.Models ZF) (U : M.Domain) : ∃ V, Next_d U V := by
  obtainₛ P, pow := ⟪𝒫(U)⟫
  obtainₛ V, r := ⟪w ∈ P | ∃ i x y, Name_d(U,w,i,x,y)⟫
  refine ⟨V,fun w => (r w).trans ⟨And.right,fun h => ⟨?_,h⟩⟩⟩
  obtain ⟨i,x,y,g⟩ := h
  exact (pow _).mpr g.2.2.2.sub

theoremₛ Next_d.unique (h : Next_d U V) (Z : M.Models ZF) (g : Next_d U W) : V = W :=
  Z.1.eq_of_same_members _ _ fun z => (h z).trans (g z).symm

theoremₛ Next_d.children (n : Next_d U V) (wv : M.mem w V) : M.MemberSubset w U := by
  obtain ⟨_,_,_,d⟩ := (n w).mp wv
  exact d.2.2.2.sub

theoremₛ Next_d.mem (n : Next_d U V) (Z : M.Models ZF) (hw : M.IsOmega ω)
    (g : Stage_d ω γ U) : M.mem U V := by
  obtain ⟨i,t,iu⟩ := g.tag Z hw 1
  exact (n U).mpr ⟨i,i,i,iu,iu,iu,draw_level t⟩

theoremₛ Next_d.sub (n : Next_d U V) (Z : M.Models ZF) (hw : M.IsOmega ω)
    (g : Stage_d ω γ U) : M.MemberSubset U V := by
  obtain ⟨i,t,iu⟩ := g.tag Z hw 0
  exact fun x xu => (n x).mpr ⟨i,x,i,iu,xu,iu,draw_old Z g.2.1 t xu⟩

theoremₛ Next_d.ordinal (n : Next_d U V) (Z : M.Models ZF) (hw : M.IsOmega ω)
    (g : Stage_d ω γ U) : M.mem γ V := by
  obtain ⟨i,t,iu⟩ := g.tag Z hw 2
  exact (n γ).mpr ⟨i,i,i,iu,iu,iu,draw_height Z g.2.2.2 t⟩

theoremₛ Next_d.only (n : Next_d U V) (Z : M.Models ZF)
    (g : Stage_d ω γ U) (wv : M.mem w V) (wo : M.IsOrdinal w) : w = γ ∨ M.mem w U := by
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) wo g.1 with e|lt|gt
  · exact .inl e
  · exact .inr (g.2.2.2.sub _ lt)
  exact (g.out Z (n.children wv _ gt)).elim

theoremₛ Next_d.stage (n : Next_d U V) (Z : M.Models ZF) (hw : M.IsOmega ω)
    (g : Stage_d ω γ U) (do' : M.IsOrdinal δ) (suc : M.SuccessorOf δ γ) :
    Stage_d ω δ V := by
  have sub := n.sub Z hw g
  refine ⟨do',fun _ a _ b => sub _ (n.children a _ b),sub_comp g.2.2.1 sub,fun x => ?_⟩
  have same : M.SameMembers x γ ↔ x = γ :=
    ⟨Z.1.eq_of_same_members x γ,by rintro rfl; exact fun _ => Iff.rfl⟩
  rw [suc x,same]
  constructor
  · rintro (lt|rfl)
    · exact ⟨sub _ (g.2.2.2.sub _ lt),g.1.mem lt⟩
    exact ⟨n.ordinal Z hw g,g.1⟩
  rintro ⟨xv,xo⟩
  exact (n.only Z g xv xo).elim Or.inr fun xu => .inl ((g.2.2.2 x).mpr ⟨xu,xo⟩)


end InfinitaryCombinatorics.Jensen.Fine
