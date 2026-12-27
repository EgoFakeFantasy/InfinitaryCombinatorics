import Formalizations.CHBracket.TwoSentence
import Formalizations.CHBracket.LargeModels

/-!
# Restriction of a spectrum inside an arbitrary model

Code the postcomposition by the retraction of the larger palette to the
smaller one. Separation is applied to the product of the vertex square
with the target palette. No external function is assumed to be a set
of the model.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal

variable {M : Structure.{1}}

abbrev canonical (z : M.Models ZF) : kpair_convention_l.Interpretation M :=
  kpair_interpretation_l M z.1 (KP.exists_pair (ZF.modelsKP z))

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate Compressed_d / compressed_m (u R w d a) in M using I :=
  ⟪∃ t x y m, kpair_sat_l(u,t,m) ∧ kpair_sat_l(t,x,y) ∧
    ∃ n ∈ w, edge_sat_l(R,x,y,n) ∧
      ((n ∈ d ∧ Formula.satisfies_extensionalEq_iff_eq(m,n)) ∨
       (¬ n ∈ d ∧ Formula.satisfies_extensionalEq_iff_eq(m,a)))⟫
end

variable (z : M.Models ZF)

theorem compression (R w d c a : M.Domain) :
    ∃ S, ∀ x, M.mem x c → ∀ y, M.mem y c → ∀ m, M.mem m d →
      (Edge_d (canonical z) S x y m ↔ ∃ n, M.mem n w ∧ Edge_d (canonical z) R x y n ∧
        ((M.mem n d ∧ m = n) ∨ (¬ M.mem n d ∧ m = a))) := by
  let I := canonical z
  obtain ⟨g,hg⟩ := ZF.exists_cartesianProduct z I c c
  obtain ⟨prod,hp⟩ := ZF.exists_cartesianProduct z I g d
  let p : UnarySchema 4 := ⟨.of_open
    (compressed_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4))
    (compressed_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl)⟩
  let ρ : Env M 4 := ⟨![R,w,d,a],fun _ => a⟩
  obtain ⟨S,hS⟩ := ZF.separation_exists_d z p ρ prod
  have mem (u) : M.mem u S ↔ M.mem u prod ∧ Compressed_d I u R w d a := by
    rw [hS,UnarySchema.denote_iff]
    unfold p
    rw [Definitional.ClosedFormula.erase_of_open,compressed_sat_l I z.1]
    rfl
  refine ⟨S,fun x hx y hy m hm => ⟨?_,?_⟩⟩
  · rintro ⟨t,ht,u,hu,hs⟩
    obtain ⟨t',x',y',m',hu',ht',n,hn,e,h⟩ := ((mem _).mp hs).2
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M hu hu'
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M ht ht'
    exact ⟨n,hn,e,h⟩
  · rintro ⟨n,hn,e,h⟩
    obtain ⟨t,ht⟩ := I.total x y
    obtain ⟨u,hu⟩ := I.total t m
    have gt := (hg t).mpr ⟨x,hx,y,hy,ht⟩
    exact ⟨t,ht,u,hu,(mem _).mpr ⟨(hp u).mpr ⟨t,gt,m,hm,hu⟩,t,x,y,m,hu,ht,n,hn,e,h⟩⟩

/-- Retract an internal rainbow relation to any nonempty subpalette. -/
theorem rainbow_retract {w d k c a : M.Domain} (sub : M.MemberSubset d w) (ha : M.mem a d)
    (h : Rainbow_d (canonical z) w k c) : Rainbow_d (canonical z) d k c := by
  classical
  obtain ⟨R,paint,hits⟩ := h
  obtain ⟨S,s⟩ := compression z R w d c a
  refine ⟨S,?_,?_⟩
  · intro x hx y hy
    obtain ⟨⟨n,hn,e⟩,symm,uniq⟩ := paint x hx y hy
    refine ⟨?_,?_,?_⟩
    · by_cases hnd : M.mem n d
      · exact ⟨n,hnd,(s _ hx _ hy _ hnd).mpr ⟨n,hn,e,.inl ⟨hnd,rfl⟩⟩⟩
      exact ⟨a,ha,(s _ hx _ hy _ ha).mpr ⟨n,hn,e,.inr ⟨hnd,rfl⟩⟩⟩
    · intro m hm f
      obtain ⟨t,ht,g,b⟩ := (s _ hx _ hy _ hm).mp f
      exact (s _ hy _ hx _ hm).mpr ⟨t,ht,symm t ht g,b⟩
    · intro m hm l hl f g
      obtain ⟨t,ht,f',b⟩ := (s _ hx _ hy _ hm).mp f
      obtain ⟨r,hr,g',b'⟩ := (s _ hx _ hy _ hl).mp g
      obtain rfl := uniq t ht r hr f' g'
      rcases b with ⟨u,rfl⟩ | ⟨u,rfl⟩ <;> rcases b' with ⟨v,rfl⟩ | ⟨v,rfl⟩ <;> simp_all only
  intro A hA eq n hn
  obtain ⟨x,hx,y,hy,ne,e⟩ := hits _ hA eq n (sub _ hn)
  exact ⟨x,hx,y,hy,ne,(s _ (hA _ hx) _ (hA _ hy) _ hn).mpr
    ⟨n,sub _ hn,e,.inl ⟨hn,rfl⟩⟩⟩

end InfinitaryCombinatorics.Formalizations.CHBracket.Object
