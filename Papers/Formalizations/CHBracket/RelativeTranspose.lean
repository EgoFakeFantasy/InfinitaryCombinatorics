import Formalizations.CHBracket.RelativeEvaluation

/-!
# Transposing a ground sequence of representatives in the source

Choose a single bound on all the entries by taking unions. Collection
and separation now give a graph whose value at each index is the
entire sequence of entries there.
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

variable {S : Structure.{1}} {κ U D : S.Domain}

set_predicate Bundle_d / bundle_m (d B a i u) in S :=
  ⟪fn0_sat_l(d,B,u) ∧ ∀ n f x, rd_entry0_sat_l(n,f,a) →
    rd_entry0_sat_l(i,x,f) → rd_entry0_sat_l(n,x,u)⟫

def bundleCode : BinarySchema 3 where
  code := closedₛ[bundle_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl]
    bundle_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest

theorem bundle_reads (e : Extensional S) (d B a i u : S.Domain) :
    bundleCode.denote (⟨![d,B,a],fun _ => a⟩ : Env S 3) i u ↔ Bundle_d (S := S) d B a i u := by
  simp only [bundleCode,BinarySchema.denote_iff,Definitional.ClosedFormula.erase_of_open]
  exact bundle_sat_l e _ _ _ _ _ _

theorem bounds_two (k : S.Models KP) (a : S.Domain) :
    ∃ B, ∀ n f i x, Rd_entry_d n f a → Rd_entry_d i x f → S.mem x B := by
  obtain ⟨C,c⟩ := entry_bound k a
  obtain ⟨H,h⟩ := KP.exists_union k C
  obtain ⟨B,b⟩ := entry_bound k H
  refine ⟨B,?_⟩
  rintro n f i x e ⟨p,r,m⟩
  exact b i x ⟨p,r,(h _).mpr ⟨_,c _ _ e,m⟩⟩

namespace Index
variable {W : Frame (S := S) κ} (P : Index W)

theorem bundle_at {d B a : W.X.Domain} (f : Fn0_d d.val P.functions a.val)
    (b : ∀ n g i x, Rd_entry_d n g a → Rd_entry_d i x g → W.X.mem x B)
    (i : W.X.Domain) (m : W.X.mem i P.carrier) :
    ∃ u, Bundle_d (S := W.X) d B a i u := by
  have K := W.base
  have sep : Sep_schema_d W.X := W.separation
  obtain ⟨D,t⟩ := KP.kprod_exists_l K d B
  obtainₛ G, r := ⟪p ∈ D | ∃ n x, kpair0_sat_l(p,n,x) ∧
    ∃ g, Rd_entry_d(n,g,a) ∧ Rd_entry_d(i,x,g)⟫ via sep
  have q : Table d B G (fun n x => ∃ g, Rd_entry_d n g a ∧ Rd_entry_d i x g) := cut_table K t r
  refine ⟨G,q.graph ?_ ?_,fun n g x e h => ?_⟩
  · intro n u
    obtain ⟨g,j,h⟩ := f.2.1 n.val u
    obtain ⟨v,rfl⟩ := P.realize j
    have e := (W.entry_iff n v.graph a).mpr h
    have k := P.eval_at v i m
    exact ⟨_,b _ _ _ _ e k,_,e,k⟩
  · rintro n _ x _ y _ ⟨g,e,h⟩ ⟨g',e',h'⟩
    have z := (W.entry_iff _ _ _).mp e
    have eq : g = g' := Subtype.ext
      ((fn0_function_l W.kp f).1.2 _ _ _ z ((W.entry_iff _ _ _).mp e'))
    subst g'
    exact Subtype.ext (P.unique (f.bound_l z).2 ((W.entry_iff _ _ _).mp h)
      ((W.entry_iff _ _ _).mp h'))
  exact (q.2 _ _).mpr ⟨(f.bound_l ((W.entry_iff _ _ _).mp e)).1,b _ _ _ _ e h,g,e,h⟩

theorem transpose {d a : W.X.Domain} (f : Fn0_d d.val P.functions a.val) :
    ∃ (B : W.X.Domain) (v : P.Rep), ∀ i (m : S.mem i P.I),
      Bundle_d (S := W.X) d B a (⟨i,W.down P.i_mem m⟩ : W.X.Domain) (P.val v i) := by
  obtain ⟨B,b⟩ := bounds_two W.base a
  let ρ : Env W.X 3 := ⟨![d,B,a],fun _ => a⟩
  have e (i) (m : W.X.mem i P.carrier) : ∃ u, bundleCode.denote ρ i u := by
    obtain ⟨u,t⟩ := P.bundle_at f b i m
    exact ⟨_,(bundle_reads W.base.1 d B a i u).mpr t⟩
  obtain ⟨C,g,t,l⟩ := W.skolem bundleCode ρ P.carrier e
  obtain ⟨v,rfl⟩ := P.rep_of_function t
  refine ⟨B,v,fun i m => ?_⟩
  let j : W.X.Domain := ⟨_,W.down P.i_mem m⟩
  exact (bundle_reads W.base.1 d B a j _).mp (l _ _ (P.eval_at v j m))

end Index
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
