-- Run after binding part and orders to the SF10 Iceberg pins.
CREATE TEMP TABLE tokens AS
SELECT DISTINCT unnest(string_split(p_name, ' ')) AS word FROM part;

SELECT count(*) AS vocabulary FROM tokens;
SELECT a.word AS needle, b.word AS container
FROM tokens a, tokens b
WHERE a.word <> b.word AND contains(b.word, a.word);

SELECT n, count(*) AS orders, sum(length(o_comment)) AS characters
FROM (
    SELECT o_comment,
        contains(o_comment,'special')::INT + contains(o_comment,'pending')::INT +
        contains(o_comment,'unusual')::INT + contains(o_comment,'express')::INT +
        contains(o_comment,'requests')::INT + contains(o_comment,'accounts')::INT +
        contains(o_comment,'packages')::INT + contains(o_comment,'deposits')::INT AS n
    FROM orders
)
GROUP BY n ORDER BY n;
