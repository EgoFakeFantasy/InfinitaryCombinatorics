import MicroLimits

/-! # The initial segment invariant

The well-order and the extension property have internal formulas,
so the induction runs through all ordinals of the ground. -/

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

set_predicate Ordered_d / ordered_m (L U) in M :=
  ⟪(∀ x ∈ U, ¬ Rd_entry_d(x,x,L)) ∧
    (∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, Rd_entry_d(x,y,L) → Rd_entry_d(y,z,L) → Rd_entry_d(x,z,L)) ∧
    (∀ x ∈ U, ∀ y ∈ U, Same_d(x,y) ∨ Rd_entry_d(x,y,L) ∨ Rd_entry_d(y,x,L)) ∧
    (∀ T, Incl_d(T,U) → (∃ x ∈ T, Same_d(x,x)) →
      ∃ x ∈ T, ∀ y ∈ T, Same_d(x,y) ∨ Rd_entry_d(x,y,L))⟫

theoremₛ ordered_iff : Ordered_d L U ↔ Order L U := by
  constructor
  · rintro ⟨a,b,c,d⟩
    exact ⟨a,fun {x y z} i j k => b x i y j z k,fun {x y} i j => c x i y j,
      fun T sub ⟨x,xt⟩ => d T sub ⟨x,xt,rfl⟩⟩
  intro o
  exact ⟨o.irr,fun _ a _ b _ c => o.trans a b c,fun _ a _ b => o.cmp a b,
    fun T sub ⟨x,h,_⟩ => o.least T sub ⟨x,h⟩⟩

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Sound_d / sound_m (ω γ U L) in M using I :=
  ⟪Stage_d(ω,γ,U) ∧ Ordered_d(L,U) ∧ FirstZero_d(U,L) ∧
    (∀ δ ∈ γ, ∀ V N, Layer_d(ω,δ,V,N) → V ∈ U ∧ Grows_d(V,N,U,L))⟫

theoremₛ Grows_d.refl (U L : M.Domain) : Grows_d U L U L := by
  refine ⟨sub_id _,fun _ _ _ yu => ⟨Or.inr,fun e => e.resolve_left fun n => n yu⟩⟩

theoremₛ Grows_d.trans (h : Grows_d U L V N) (g : Grows_d V N X R) :
    Grows_d U L X R := by
  classical
  refine ⟨sub_comp h.1 g.1,fun x xu y yx => ?_⟩
  rw [g.2 x (h.1 x xu) y yx]
  by_cases yv : M.mem y V
  · rw [h.2 x xu y yv]
    exact ⟨fun e => e.resolve_left fun n => n yv,Or.inr⟩
  exact ⟨fun _ => .inl (fun yu => yv (h.1 _ yu)),fun _ => .inl yv⟩

theoremₛ Grows_d.down (g : Grows_d U L V N) (o : Order N V)
    (xv : M.mem x V) (yu : M.mem y U) (e : Rd_entry_d x y N) : M.mem x U :=
  Classical.byContradiction fun n => o.asymm xv (g.1 _ yu) e ((g.2 _ yu x xv).mpr (.inl n))

variable {Z : M.Models ZF}

theoremₛ Sound_d.well (h : Sound_d (pairs Z) ω γ U L) : Order L U :=
  ordered_iff.mp h.2.1

theoremₛ BaseOrder_d.sound (h : BaseOrder_d ω L) (Z : M.Models ZF) (wo : M.IsOrdinal ω) :
    Sound_d (pairs Z) ω ω ω L := by
  refine ⟨⟨wo,wo.transitive,sub_id _,fun x => ⟨fun m => ⟨m,wo.mem m⟩,And.left⟩⟩,
    ordered_iff.mpr ⟨?_,?_,?_,?_⟩,?_,?_⟩
  · exact fun x _ e => KP.mem_irrefl_d (ZF.modelsKP Z) x ((h.2 x x).mp e).2.2
  · intro x y z xw _ zw a b
    exact (h.2 x z).mpr ⟨xw,zw,(wo.mem zw).transitive _ ((h.2 _ _).mp b).2.2 _
      ((h.2 _ _).mp a).2.2⟩
  · intro x y xw yw
    exact (wo.compare_eq_l Z.1 xw yw).imp_right fun e => e.imp
      (fun a => (h.2 x y).mpr ⟨xw,yw,a⟩) (fun a => (h.2 y x).mpr ⟨yw,xw,a⟩)
  · intro T sub ne
    obtain ⟨x,xt,m⟩ := po_ordinal_min_l (ZF.modelsKP Z) (fun _ v => wo.mem (sub _ v)) ne
    exact ⟨x,xt,fun y yt => (m y yt).imp_right fun xy => (h.2 x y).mpr ⟨sub _ xt,sub _ yt,xy⟩⟩
  · intro i iw t x xw
    rcases wo.compare_eq_l Z.1 iw xw with e|l|r
    · exact .inl e
    · exact .inr ((h.2 i x).mpr ⟨iw,xw,l⟩)
    exact (t x r).elim
  · intro δ d _ _ l
    exact (KP.mem_irrefl_d (ZF.modelsKP Z) δ (l.1 _ d)).elim

theoremₛ Sound_d.succ (h : Sound_d (pairs Z) ω γ U L)
    (hw : M.IsOmega ω) (l : Layer_d (pairs Z) ω γ U L) (o : M.IsOrdinal δ)
    (s : M.SuccessorOf δ γ) (n : Next_d U V) (k : Sorted_d U L V N) :
    Sound_d (pairs Z) ω δ V N := by
  have init := k.grows Z hw h.1 h.well h.2.2.1 n
  refine ⟨n.stage Z hw h.1 o s,ordered_iff.mpr (k.order Z h.well n),
    init.zero Z hw h.1.2.2.1 h.2.2.1,?_⟩
  intro ξ xd X P b
  rcases (succ_iff Z s ξ).mp xd with xg|rfl
  · obtain ⟨m,r⟩ := h.2.2.2 ξ xg X P b
    exact ⟨init.1 X m,r.trans init⟩
  obtain ⟨rfl,rfl⟩ := l.unique b
  exact ⟨n.mem Z hw h.1,init⟩

/-- The induction hypothesis before γ, for use in the limit argument. -/
def PriorSound (Z : M.Models ZF) (ω γ : M.Domain) : Prop :=
  ∀ {δ V N}, M.mem δ γ → Layer_d (pairs Z) ω δ V N → Sound_d (pairs Z) ω δ V N

theoremₛ PriorSound.compare (p : PriorSound Z ω γ)
    (dg : M.mem δ γ) (h : Layer_d (pairs Z) ω δ V N)
    (eg : M.mem η γ) (g : Layer_d (pairs Z) ω η X R) :
    Grows_d V N X R ∨ Grows_d X R V N := by
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) h.ord g.ord with rfl|l|r
  · obtain ⟨rfl,rfl⟩ := h.unique g
    exact .inl (Grows_d.refl _ _)
  · exact .inl ((p eg g).2.2.2 _ l _ _ h).2
  exact .inr ((p dg h).2.2.2 _ r _ _ g).2


end InfinitaryCombinatorics.Jensen.Fine
