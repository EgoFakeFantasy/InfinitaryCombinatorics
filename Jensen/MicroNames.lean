import MicroSuccessor

/-! # Least names

Minimize the three coordinates in turn, using the internal
well-order of U each time. We minimize over names for any nonempty
set of values. Singletons give canonical names, and the same
argument gives well-foundedness on the next level. -/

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

set_predicate Lex_d / lex_m (L i x y k a b) in M :=
  ⟪Rd_entry_d(i,k,L) ∨ (Same_d(i,k) ∧
    (Rd_entry_d(x,a,L) ∨ (Same_d(x,a) ∧ Rd_entry_d(y,b,L))))⟫

set_predicate Low_d / low_m (U L w i x y) in M :=
  ⟪Name_d(U,w,i,x,y) ∧ ∀ k a b, Name_d(U,w,k,a,b) → ¬ Lex_d(L,k,a,b,i,x,y)⟫

set_predicate EarlierName_d / earlierName_m (U L w v) in M :=
  ⟪∃ i x y k a b, Low_d(U,L,w,i,x,y) ∧ Low_d(U,L,v,k,a,b) ∧ Lex_d(L,i,x,y,k,a,b)⟫

theoremₛ Name_d.irrefl (h : Name_d U w i x y) (o : Order L U) : ¬ Lex_d L i x y i x y := by
  rintro (a|⟨_,a|⟨_,a⟩⟩)
  · exact o.irr _ h.1 a
  · exact o.irr _ h.2.1 a
  · exact o.irr _ h.2.2.1 a

theoremₛ Name_d.trans (h : Name_d U w i x y) (g : Name_d U v k a b)
    (f : Name_d U u m p q) (o : Order L U) (l : Lex_d L i x y k a b)
    (r : Lex_d L k a b m p q) : Lex_d L i x y m p q :=
  po_lex_trans_l (R := fun x y => Rd_entry_d x y L)
    (o.trans h.1 g.1 f.1) (o.trans h.2.1 g.2.1 f.2.1)
    (o.trans h.2.2.1 g.2.2.1 f.2.2.1) l r

theoremₛ Name_d.compare (h : Name_d U w i x y) (g : Name_d U v k a b) (o : Order L U) :
    (i = k ∧ x = a ∧ y = b) ∨ Lex_d L i x y k a b ∨ Lex_d L k a b i x y := by
  rcases o.cmp h.1 g.1 with rfl|f|f
  · rcases o.cmp h.2.1 g.2.1 with rfl|f|f
    · rcases o.cmp h.2.2.1 g.2.2.1 with rfl|f|f
      · exact .inl ⟨rfl,rfl,rfl⟩
      · exact .inr (.inl (.inr ⟨rfl,.inr ⟨rfl,f⟩⟩))
      exact .inr (.inr (.inr ⟨rfl,.inr ⟨rfl,f⟩⟩))
    · exact .inr (.inl (.inr ⟨rfl,.inl f⟩))
    exact .inr (.inr (.inr ⟨rfl,.inl f⟩))
  · exact .inr (.inl (.inl f))
  exact .inr (.inr (.inl f))

theoremₛ Low_d.unique (h : Low_d U L w i x y) (g : Low_d U L w k a b) (o : Order L U) :
    i = k ∧ x = a ∧ y = b :=
  (h.1.compare g.1 o).resolve_right fun e =>
    e.elim (g.2 _ _ _ h.1) (h.2 _ _ _ g.1)

theoremₛ EarlierName_d.test (h : Low_d U L w i x y) (g : Low_d U L v k a b)
    (o : Order L U) : EarlierName_d U L w v ↔ Lex_d L i x y k a b := by
  refine ⟨?_,fun l => ⟨i,x,y,k,a,b,h,g,l⟩⟩
  rintro ⟨_,_,_,_,_,_,h',g',l⟩
  obtain ⟨rfl,rfl,rfl⟩ := h.unique h' o
  obtain ⟨rfl,rfl,rfl⟩ := g.unique g' o
  exact l

theoremₛ min_name (Z : M.Models ZF) (o : Order L U) (step : Next_d U V)
    (sub : M.MemberSubset T V) (ne : ∃ w, M.mem w T) :
    ∃ w, M.mem w T ∧ ∃ i x y, Low_d U L w i x y ∧
      ∀ v, M.mem v T → ∀ k a b, Name_d U v k a b → ¬ Lex_d L k a b i x y := by
  obtain ⟨w,wt⟩ := ne
  obtain ⟨i,x,y,n⟩ := (step _).mp (sub _ wt)
  obtainₛ D, r := ⟪k ∈ U | ∃ v ∈ T, ∃ a b, Name_d(U,v,k,a,b)⟫
  obtain ⟨k,kd,m⟩ := o.least D (fun _ h => ((r _).mp h).1)
    ⟨i,(r _).mpr ⟨n.1,w,wt,x,y,n⟩⟩
  obtain ⟨ku,v,vt,a,b,g⟩ := (r _).mp kd
  obtainₛ E, s := ⟪x ∈ U | ∃ v ∈ T, ∃ y, Name_d(U,v,k,x,y)⟫
  obtain ⟨c,ce,l⟩ := o.least E (fun _ h => ((s _).mp h).1)
    ⟨a,(s _).mpr ⟨g.2.1,v,vt,b,g⟩⟩
  obtain ⟨cu,d,dt,e,f⟩ := (s _).mp ce
  obtainₛ F, t := ⟪y ∈ U | ∃ v ∈ T, Name_d(U,v,k,c,y)⟫
  obtain ⟨j,jf,p⟩ := o.least F (fun _ h => ((t _).mp h).1)
    ⟨e,(t _).mpr ⟨f.2.2.1,d,dt,f⟩⟩
  obtain ⟨ju,u,ut,h⟩ := (t _).mp jf
  have first : ∀ v, M.mem v T → ∀ i a b, Name_d U v i a b → ¬ Lex_d L i a b k c j := by
    rintro v₁ vt₁ i₁ a₁ b₁ g₁ (e₁|⟨rfl,e₁|⟨rfl,e₁⟩⟩)
    · rcases m _ ((r i₁).mpr ⟨g₁.1,v₁,vt₁,a₁,b₁,g₁⟩) with rfl|e'
      · exact o.irr _ ku e₁
      exact o.asymm g₁.1 ku e₁ e'
    · rcases l _ ((s a₁).mpr ⟨g₁.2.1,v₁,vt₁,b₁,g₁⟩) with rfl|e'
      · exact o.irr _ cu e₁
      exact o.asymm g₁.2.1 cu e₁ e'
    · rcases p _ ((t b₁).mpr ⟨g₁.2.2.1,v₁,vt₁,g₁⟩) with rfl|e'
      · exact o.irr _ ju e₁
      exact o.asymm g₁.2.2.1 ju e₁ e'
  exact ⟨u,ut,k,c,j,⟨h,first u ut⟩,first⟩

theoremₛ low_ex (Z : M.Models ZF) (o : Order L U) (step : Next_d U V)
    (wv : M.mem w V) : ∃ i x y, Low_d U L w i x y := by
  obtainₛ T, r := ⟪x ∈ V | Same_d(x,w)⟫
  obtain ⟨v,vt,i,x,y,h,_⟩ := min_name Z o step (T := T) (fun _ g => ((r _).mp g).1)
    ⟨w,(r _).mpr ⟨wv,rfl⟩⟩
  obtain rfl := ((r _).mp vt).2
  exact ⟨i,x,y,h⟩


end InfinitaryCombinatorics.Jensen.Fine
