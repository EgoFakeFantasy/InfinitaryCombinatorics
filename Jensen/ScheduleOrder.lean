import ScheduleGrid

/-! # The order on the schedule

Compare phase indices first and use the colex order of supports
inside a phase. Minimality on an arbitrary ground set follows by
two projections and works for every internally finite support. -/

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

set_predicate Ahead_d / ahead_m (L e f) in M :=
  ⟪∃ p q n m, Key_d(e,p,n) ∧ Key_d(f,q,m) ∧
    (n ∈ m ∨ (Same_d(n,m) ∧ Less_d(L,p,q)))⟫

set_predicate Priority_d / priority_m (L E W) in M :=
  ⟪Graph_d(W) ∧ ∀ e f, Rd_entry_d(e,f,W) ↔ e ∈ E ∧ f ∈ E ∧ Ahead_d(L,e,f)⟫

theoremₛ priority_ex (Z : M.Models ZF) (L E : M.Domain) :
    ∃ W, Priority_d L E W := by
  let I := pairs Z
  obtainₛ W, g, r := ⟪e, f ∈ E | Ahead_d(L,e,f)⟫ using I
  exact ⟨W,g.1,r⟩

theoremₛ Priority_d.unique (h : Priority_d L E W) (Z : M.Models ZF)
    (g : Priority_d L E R) : W = R :=
  h.1.eq Z g.1 fun e f => (h.2 e f).trans (g.2 e f).symm

theoremₛ Priority_d.test (h : Priority_d L E W) (ee : M.mem e E) (fe : M.mem f E)
    (u : Key_d e p n) (v : Key_d f q m) :
    Rd_entry_d e f W ↔ M.mem n m ∨ (n = m ∧ Less_d L p q) := by
  rw [h.2 e f]
  refine ⟨?_,fun t => ⟨ee,fe,_,_,_,_,u,v,t⟩⟩
  rintro ⟨_,_,_,_,_,_,a,b,c⟩
  obtain ⟨rfl,rfl⟩ := u.unique a
  obtain ⟨rfl,rfl⟩ := v.unique b
  exact c

theoremₛ pair_least (Z : M.Models ZF) (W : M.Domain)
    (least : ∀ t, M.MemberSubset t E → (∃ x, M.mem x t) →
      ∃ x, M.mem x t ∧ ∀ y, M.mem y t → x = y ∨ Rd_entry_d x y W)
    (ee : M.mem e E) (fe : M.mem f E) :
    e = f ∨ Rd_entry_d e f W ∨ Rd_entry_d f e W := by
  obtainₛ T, t := ⟪{e,f}⟫
  have sub : M.MemberSubset T E := fun x h =>
    ((t x).mp h).elim (fun a => a.symm ▸ ee) (fun a => a.symm ▸ fe)
  have et := (t e).mpr (.inl rfl)
  have ft := (t f).mpr (.inr rfl)
  obtain ⟨x,xt,m⟩ := least T sub ⟨e,et⟩
  rcases (t x).mp xt with rfl|rfl
  · exact (m f ft).imp_right Or.inl
  exact (m e et).imp Eq.symm Or.inr

variable {Z : M.Models ZF}

theoremₛ Grid.least (g : Grid Z ω U E) (hw : M.IsOmega ω) (o : Order L U)
    (w : Priority_d L E W) (T : M.Domain) (sub : M.MemberSubset T E)
    (ne : ∃ x, M.mem x T) :
    ∃ x, M.mem x T ∧ ∀ y, M.mem y T → x = y ∨ Rd_entry_d x y W := by
  obtainₛ D, r := ⟪n ∈ ω | ∃ e ∈ T, IndexOf_d(e,n)⟫
  obtain ⟨e,et⟩ := ne
  obtain ⟨p,n,b⟩ := g.key (sub _ et)
  have nw := (g.read (sub _ et) b).2.2
  obtain ⟨m,md,min⟩ := po_ordinal_min_l (ZF.modelsKP Z)
    (fun _ h => (hw.isOrdinal (ZF.modelsKP Z)).mem ((r _).mp h).1)
    ⟨n,(r n).mpr ⟨nw,e,et,p,b⟩⟩
  obtain ⟨_,f,ft,q,k⟩ := (r m).mp md
  obtainₛ P, pow := ⟪𝒫(U)⟫
  obtainₛ A, s := ⟪x ∈ P | ∃ e ∈ T, Key_d(e,x,m)⟫
  have qa := (s q).mpr ⟨(pow q).mpr (g.read (sub _ ft) k).2.1,f,ft,k⟩
  obtain ⟨a,aa,l⟩ := o.parameters Z hw ⟨q,qa⟩ (by
    intro u ua
    obtain ⟨up,y,yt,key⟩ := (s u).mp ua
    exact ⟨(g.read (sub _ yt) key).1,(pow _).mp up⟩)
  obtain ⟨_,x,xt,u⟩ := (s a).mp aa
  refine ⟨x,xt,fun y yt => ?_⟩
  obtain ⟨c,i,v⟩ := g.key (sub _ yt)
  obtain ⟨_,cu,iw⟩ := g.read (sub _ yt) v
  have cmp := w.test (sub _ xt) (sub _ yt) u v
  rcases min i ((r i).mpr ⟨iw,y,yt,c,v⟩) with eq|lt
  · subst i
    rcases l c ((s c).mpr ⟨(pow c).mpr cu,y,yt,v⟩) with rfl|h
    · exact .inl (g.uniq (sub _ xt) (sub _ yt) u v)
    exact .inr (cmp.mpr (.inr ⟨rfl,h⟩))
  exact .inr (cmp.mpr (.inl lt))

theoremₛ Grid.order (g : Grid Z ω U E) (hw : M.IsOmega ω) (o : Order L U)
    (w : Priority_d L E W) : Order W E := by
  have le := g.least hw o w
  refine ⟨?_,?_,fun {_ _} a b => pair_least Z W le a b,le⟩
  · intro e ee r
    obtain ⟨p,n,h⟩ := g.key ee
    rcases (w.test ee ee h h).mp r with l|⟨_,l⟩
    · exact KP.mem_irrefl_d (ZF.modelsKP Z) n l
    obtain ⟨a,m,b,_⟩ := l
    exact b m
  intro e f t ee fe te ef ft
  obtain ⟨p,n,a⟩ := g.key ee
  obtain ⟨q,m,b⟩ := g.key fe
  obtain ⟨r,k,c⟩ := g.key te
  have pu := (g.read ee a).2.1
  have qu := (g.read fe b).2.1
  obtain ⟨_,ru,kw⟩ := g.read te c
  apply (w.test ee te a c).mpr
  rcases (w.test ee fe a b).mp ef with l|⟨rfl,l⟩ <;>
    rcases (w.test fe te b c).mp ft with h|⟨rfl,h⟩
  · exact .inl (((hw.isOrdinal (ZF.modelsKP Z)).mem kw).transitive _ h _ l)
  · exact .inl l
  · exact .inl h
  exact .inr ⟨rfl,l.trans h o pu qu ru⟩


end InfinitaryCombinatorics.Jensen.Fine
