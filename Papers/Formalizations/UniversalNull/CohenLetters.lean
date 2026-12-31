import Formalizations.UniversalNull.CohenGrid
import Formalizations.UniversalNull.TraceTickets

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P Q f g h x y u v a b i j m n r s t X Y A B V T : M.Domain}
variable {R D k l p q c d A₀ N O C E F G H I J K L S U W z o : M.Domain}
variable {X₀ X₁ Y₀ Y₁ E₀ E₁ W₀ W₁ V₀ V₁ T₀ T₁ u₀ u₁ a₀ a₁ b₀ b₁ c₀ c₁ n₀ n₁ : M.Domain}
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "fn" => M.IsSetFunctionFromTo pairs
open YesMetaZFC.SetTheory.Internal
variable {μ ν ξ η α β γ δ ρ σ τ E₂ X₂ Y₂ K₀ K₁ K₂ A₁ A₂ : M.Domain}
variable {e e₀ e₁ d₀ d₁ t₀ t₁ s₀ s₁ p₀ p₁ q₀ q₁ r₀ r₁ : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w)
variable (alphabet : prod Y T w)
    (strings : ∀ p, M.mem p F ↔ Fn_d pairs w w Y p)
    (ord : Cond_order_d M B R z) (ed : M.MemberSubset e B) (dd : M.MemberSubset d B)
local_alias "step" => ord.trans
variable (grid : CohenGrid_d M e d R F L)

section
variable (M : Structure.{u})
set_predicate Letter_d / letter_m (e d F L i b n x) in M :=
  ⟪∃ a p u, cell_sat_l(e,d,F,L,a,p,x) ∧ kpair_sat_l(u,b,n) ∧ entry_sat_l(i,u,p)⟫
end

include grid in
theoremₛ same_letter (hr : M.mem r e)
    (l : Letter_d M e d F L i b n x) (l' : Letter_d M e d F L i c m y)
    (rx : ent r x R) (ry : ent r y R) : b = c ∧ n = m := by
  obtain_dep ⟨a,p,u,cell,h,iu⟩ := l
  obtain_dep ⟨a',q,v,cell',h',iv⟩ := l'
  have eq := grid.2.2.2 a p x cell a' q y cell' r hr rx ry i u v iu iv
  subst v
  exact kpair_injective_l M h h'

variable (J₀ : kpair_convention_l.Interpretation M) in
set_predicate LetterTable_d / letterTable_m (w T e d F L W) in M using J₀ :=
  ⟪∀ i ∈ w, ∀ b ∈ T, ∀ x ∈ e, answer_sat_l(W,i,b,x) ↔
    cheap_sat_l(w,i,b) ∧ ∃ n ∈ w, letter_sat_l(e,d,F,L,i,b,n,x)⟫

include Z grid in
theoremₛ clopen_letters (w T : M.Domain) :
    ∃ W, LetterTable_d pairs w T e d F L W ∧ Paid_d pairs w T e R W := by
  obtainₛ I,pr := ⟪w × T⟫ using pairs
  obtainₛ E,join := ⟪I ∪ e⟫
  obtainₛ W,_gr,law := ⟪t,x ∈ E | ∃ i ∈ w, ∃ b ∈ T, kpair_sat_l(t,i,b) ∧
    cheap_sat_l(w,i,b) ∧ ∃ n ∈ w, letter_sat_l(e,d,F,L,i,b,n,x)⟫ using pairs
  have read : LetterTable_d pairs w T e d F L W := by
    intro i hi b hb x hx
    constructor
    · rintro ⟨t,kt,tx⟩
      obtain_dep ⟨_,_,i',_,b',_,kt',out⟩ := (law t x).mp tx
      obtain_dep ⟨rfl,rfl⟩ := kpair_injective_l M kt kt'
      exact out
    intro h
    obtain_dep ⟨t,kt⟩ := (pairs).total i b
    exact ⟨t,kt,(law t x).mpr ⟨(join t).mpr (.inl ((pr t).mpr ⟨i,hi,b,hb,kt⟩)),
      (join x).mpr (.inr hx),i,hi,b,hb,kt,h⟩⟩
  refine ⟨W,read,fun i hi b hb x hx ans => ((read i hi b hb x hx).mp ans).1,?_⟩
  rintro r hr i hi b hb c hc ⟨x,hx,rx,ix⟩ ⟨y,hy,ry,iy⟩
  obtain_dep ⟨_,n,_,l⟩ := (read i hi b hb x hx).mp ix
  obtain_dep ⟨_,m,_,l'⟩ := (read i hi c hc y hy).mp iy
  exact (same_letter grid hr l l' rx ry).1

include Z in
theoremₛ ticket_table (w T e d R H W α : M.Domain) :
    ∃ C, Earns_d pairs w T d e R H W α C ∧ ∀ i, M.mem i w → ∀ n, M.mem n w →
      ∀ x, M.mem x e → Ticket_d pairs w T d e R H W α i n x → Answer_d M C i n x := by
  obtainₛ I,pr := ⟪w × w⟫ using pairs
  obtainₛ E,join := ⟪I ∪ e⟫
  obtainₛ C,_gr,law := ⟪t,x ∈ E | ∃ i ∈ w, ∃ n ∈ w, kpair_sat_l(t,i,n) ∧
    ticket_sat_l(w,T,d,e,R,H,W,α,i,n,x)⟫ using pairs
  refine ⟨C,?_,?_⟩
  · rintro i hi n hn x hx ⟨t,kt,tx⟩
    obtain_dep ⟨_,_,i',_,n',_,kt',out⟩ := (law t x).mp tx
    obtain_dep ⟨rfl,rfl⟩ := kpair_injective_l M kt kt'
    exact out
  intro i hi n hn x hx h
  obtain_dep ⟨t,kt⟩ := (pairs).total i n
  exact ⟨t,kt,(law t x).mpr ⟨(join t).mpr (.inl ((pr t).mpr ⟨i,hi,n,hn,kt⟩)),
    (join x).mpr (.inr hx),i,hi,n,hn,kt,h⟩⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
