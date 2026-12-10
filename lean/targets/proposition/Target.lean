import Mathlib

/- The three initial interior faces are (o,a,b), (o,b,c), and (o,c,a).
   Seed indices 0, 1, 2, and 3 denote a, b, c, and o.
   Adapted from Md. Rad Sarar Anando, MathOverflow 516405, revision 1,
   and the corresponding TrureTuring graph construction. -/

/-- An inner face at the indicated stage. Each child is indexed by its omitted corner. -/
abbrev ApollonianFace : ℕ → Type
  | 0 => Fin 3
  | n + 1 => ApollonianFace n × Fin 3

/-- Old vertices persist, and a distinct new vertex is inserted in each inner face. -/
abbrev ApollonianVertex : ℕ → Type
  | 0 => Fin 4
  | n + 1 => ApollonianVertex n ⊕ ApollonianFace n

instance apollonianFaceFintype : (n : ℕ) → Fintype (ApollonianFace n)
  | 0 => inferInstanceAs (Fintype (Fin 3))
  | n + 1 => @instFintypeProd _ _ (apollonianFaceFintype n) inferInstance

instance apollonianFaceDecidableEq : (n : ℕ) → DecidableEq (ApollonianFace n)
  | 0 => inferInstanceAs (DecidableEq (Fin 3))
  | n + 1 => by
    letI := apollonianFaceDecidableEq n
    exact inferInstanceAs (DecidableEq (ApollonianFace n × Fin 3))

instance apollonianVertexFintype : (n : ℕ) → Fintype (ApollonianVertex n)
  | 0 => inferInstanceAs (Fintype (Fin 4))
  | n + 1 => by
    letI := apollonianVertexFintype n
    exact inferInstanceAs (Fintype (ApollonianVertex n ⊕ ApollonianFace n))

instance apollonianVertexDecidableEq : (n : ℕ) → DecidableEq (ApollonianVertex n)
  | 0 => inferInstanceAs (DecidableEq (Fin 4))
  | n + 1 => by
    letI := apollonianVertexDecidableEq n
    exact inferInstanceAs (DecidableEq (ApollonianVertex n ⊕ ApollonianFace n))

/-- The three corners of every inner face. A child replaces its omitted corner by its centre. -/
def apollonianCorner : (n : ℕ) → ApollonianFace n → Fin 3 → ApollonianVertex n
  | 0, f, i => if i = 0 then 3 else if i = 1 then f.castSucc else (f + 1).castSucc
  | n + 1, (f, i), j => if j = i then Sum.inr f else Sum.inl (apollonianCorner n f j)

/-- Membership in the actual corner triple. -/
def ApollonianIncident (n : ℕ) (f : ApollonianFace n) (v : ApollonianVertex n) : Prop := ∃ i, apollonianCorner n f i = v

instance apollonianIncidentDecidable (n : ℕ) (f : ApollonianFace n) (v : ApollonianVertex n) :
    Decidable (ApollonianIncident n f v) := inferInstanceAs (Decidable (∃ i, apollonianCorner n f i = v))

/-- Unweighted adjacency retains old edges and joins each new vertex to its three corners. -/
def apollonianAdjacent : (n : ℕ) → ApollonianVertex n → ApollonianVertex n → Prop
  | 0, u, v => u ≠ v
  | n + 1, Sum.inl u, Sum.inl v => apollonianAdjacent n u v
  | n + 1, Sum.inl u, Sum.inr f => ApollonianIncident n f u
  | n + 1, Sum.inr f, Sum.inl v => ApollonianIncident n f v
  | _ + 1, Sum.inr _, Sum.inr _ => False

instance apollonianAdjacentDecidable : (n : ℕ) → DecidableRel (apollonianAdjacent n)
  | 0 => inferInstanceAs (DecidableRel fun u v : Fin 4 => u ≠ v)
  | n + 1 => fun u v => by
    cases u <;> cases v <;> simp only [apollonianAdjacent]
    · exact apollonianAdjacentDecidable n _ _
    all_goals infer_instance

/-- The finite simple graph obtained by simultaneous subdivision of inner faces only. -/
def apollonianGraph (n : ℕ) : SimpleGraph (ApollonianVertex n) where
  Adj := apollonianAdjacent n
  symm := ⟨by
    induction n with
    | zero => exact fun _ _ => Ne.symm
    | succ n ih => intro u v; cases u <;> cases v <;> simp_all [apollonianAdjacent]⟩
  loopless := ⟨by
    induction n with
    | zero => intro u; exact not_not_intro rfl
    | succ n ih => intro u; cases u <;> simp_all [apollonianAdjacent]⟩

instance apollonianGraphDecidable (n : ℕ) : DecidableRel (apollonianGraph n).Adj := apollonianAdjacentDecidable n

/-- The seed vertices are retained by the canonical old-vertex inclusions. -/
def apollonianSeed : (n : ℕ) → Fin 4 → ApollonianVertex n
  | 0, v => v
  | n + 1, v => Sum.inl (apollonianSeed n v)

private theorem apollonianSeed_injective (n : ℕ) : Function.Injective (apollonianSeed n) := by
  induction n with
  | zero => exact Function.injective_id
  | succ n ih => exact Sum.inl_injective.comp ih

/-- The finite vertex set contains all four distinct seed vertices. -/
private theorem apollonian_card_vertex_ge_four (n : ℕ) : 4 ≤ Fintype.card (ApollonianVertex n) := by
  simpa using Fintype.card_le_of_injective (apollonianSeed n) (apollonianSeed_injective n)

/-- The zero-based index one, with its bound supplied by the persistent seed vertices. -/
private def apollonianSecondIndex (n : ℕ) : Fin (Fintype.card (ApollonianVertex n)) :=
  ⟨1, lt_of_lt_of_le (by decide : 1 < 4) (apollonian_card_vertex_ge_four n)⟩

/-- The second largest real eigenvalue of ordinary adjacency, counting multiplicity. -/
private noncomputable def apollonianSecondEigenvalue (n : ℕ) : ℝ :=
  ((apollonianGraph n).isHermitian_adjMatrix ℝ).eigenvalues₀ (apollonianSecondIndex n)

def wishpool_target_prop : Prop :=
  Filter.Tendsto (fun n : ℕ => apollonianSecondEigenvalue n / (2 : ℝ) ^ ((n : ℝ) / 2))
    Filter.atTop (nhds (Real.sqrt 2))
